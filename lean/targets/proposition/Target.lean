import Mathlib

open MeasureTheory Filter
open scoped BigOperators ENNReal Matrix Topology

/-- Entries strictly above the diagonal. -/
abbrev CDYWignerLogEnergy.UpperIndex (n : ℕ) :=
  {ij : Fin n × Fin n // ij.1 < ij.2}

/-- Complete the sampled entries to a Hermitian matrix. -/
noncomputable def CDYWignerLogEnergy.matrix {n : ℕ}
    (diag : Fin n → ℝ) (upper : CDYWignerLogEnergy.UpperIndex n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j =>
    if hij : i < j then upper ⟨(i, j), hij⟩
    else if hji : j < i then star (upper ⟨(j, i), hji⟩)
    else (diag i : ℂ)

theorem CDYWignerLogEnergy.matrix_isHermitian {n : ℕ}
    (diag : Fin n → ℝ) (upper : CDYWignerLogEnergy.UpperIndex n → ℂ) :
    (CDYWignerLogEnergy.matrix diag upper).IsHermitian := by
  change (CDYWignerLogEnergy.matrix diag upper)ᴴ = CDYWignerLogEnergy.matrix diag upper
  apply Matrix.ext
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [Matrix.conjTranspose_apply, CDYWignerLogEnergy.matrix, hij, not_lt_of_gt hij]
  · simp [Matrix.conjTranspose_apply, CDYWignerLogEnergy.matrix, Complex.star_def]
  · simp [Matrix.conjTranspose_apply, CDYWignerLogEnergy.matrix, hji, not_lt_of_gt hji]

/-- Fixed real diagonal law and centered complex off-diagonal law. -/
def CDYWignerLogEnergy.EntryLaws (diag : Measure ℝ) (upper : Measure ℂ) : Prop :=
  diag Set.univ = 1 ∧ Integrable (fun x : ℝ => x ^ 2) diag ∧
    upper Set.univ = 1 ∧ Integrable (fun z : ℂ => z) upper ∧
    Integrable (fun z : ℂ => ‖z‖ ^ 2) upper ∧
    (∫ z : ℂ, z ∂upper) = 0 ∧ (∫ z : ℂ, ‖z‖ ^ 2 ∂upper) = 1

/-- The uniform measure on the eigenvalues of the matrix divided by √n. -/
noncomputable def CDYWignerLogEnergy.empiricalSpectralMeasure (n : ℕ)
    (diag : Fin n → ℝ) (upper : CDYWignerLogEnergy.UpperIndex n → ℂ) : Measure ℝ :=
  (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, Measure.dirac
    ((CDYWignerLogEnergy.matrix_isHermitian diag upper).eigenvalues i / Real.sqrt (n : ℝ))

/-- Average the empirical spectral measure over the two independent families of entries. -/
noncomputable def CDYWignerLogEnergy.meanSpectralMeasure (n : ℕ)
    (diag : Measure ℝ) (upper : Measure ℂ) : Measure ℝ :=
  ((Measure.pi (fun _ : Fin n => diag)).prod
    (Measure.pi (fun _ : CDYWignerLogEnergy.UpperIndex n => upper))).bind
    (fun sample => CDYWignerLogEnergy.empiricalSpectralMeasure n sample.1 sample.2)

noncomputable def CDYWignerLogEnergy.secondMoment (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ

noncomputable def CDYWignerLogEnergy.logPositiveKernel (x y : ℝ) : ℝ≥0∞ :=
  if x = y then ∞ else ENNReal.ofReal (max (Real.log (1 / |x - y|)) 0)

noncomputable def CDYWignerLogEnergy.logNegativeKernel (x y : ℝ) : ℝ≥0∞ :=
  if x = y then 0 else ENNReal.ofReal (max (-Real.log (1 / |x - y|)) 0)

noncomputable def CDYWignerLogEnergy.logarithmicEnergy (μ : Measure ℝ) : EReal :=
  (∫⁻ x, ∫⁻ y, CDYWignerLogEnergy.logPositiveKernel x y ∂μ ∂μ : EReal) -
    (∫⁻ x, ∫⁻ y, CDYWignerLogEnergy.logNegativeKernel x y ∂μ ∂μ : EReal)

noncomputable def CDYWignerLogEnergy.penalizedEnergy (μ : Measure ℝ) : EReal :=
  CDYWignerLogEnergy.logarithmicEnergy μ +
    ENNReal.toEReal (CDYWignerLogEnergy.secondMoment μ / 2)

noncomputable def CDYWignerLogEnergy.semicircle : Measure ℝ :=
  Measure.withDensity volume
    (fun x : ℝ => ENNReal.ofReal (Real.sqrt (max (4 - x ^ 2) 0) / (2 * Real.pi)))

/-- Chafaï–Dadoun–Youssef, Question 1.1 with the source's second moment normalization. -/
def wishpool_target_prop : Prop :=
  ∀ (diag : Measure ℝ) (upper : Measure ℂ),
    CDYWignerLogEnergy.EntryLaws diag upper →
    (∀ n : ℕ, CDYWignerLogEnergy.secondMoment
      (CDYWignerLogEnergy.meanSpectralMeasure (n + 1) diag upper) = 1) →
    let energy := fun n : ℕ => CDYWignerLogEnergy.penalizedEnergy
      (CDYWignerLogEnergy.meanSpectralMeasure (n + 1) diag upper)
    (∀ n : ℕ, energy (n + 1) ≤ energy n) ∧
      Tendsto energy atTop (nhds (CDYWignerLogEnergy.penalizedEnergy CDYWignerLogEnergy.semicircle))
