import Target

open MeasureTheory Filter
open scoped BigOperators ENNReal Matrix Topology

noncomputable def diagLaw : Measure ℝ := Measure.dirac 1

noncomputable def upperLaw : Measure ℂ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1)

theorem upperLaw_finite : IsFiniteMeasure upperLaw := by
  apply MeasureTheory.IsFiniteMeasure.mk
  norm_num [upperLaw, Measure.add_apply, Measure.smul_apply]

theorem entryLaws : CDYWignerLogEnergy.EntryLaws diagLaw upperLaw := by
  unfold CDYWignerLogEnergy.EntryLaws
  have hfinite : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num
  refine ⟨by simp [diagLaw], by unfold diagLaw; exact integrable_dirac (by simp), ?_, ?_, ?_, ?_, ?_⟩
  · change upperLaw Set.univ = 1
    simp only [upperLaw, Measure.add_apply, Measure.smul_apply, MeasurableSet.univ,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    have h : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
      rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.div_self] <;> norm_num
    exact h
  · apply Integrable.add_measure
    all_goals exact (integrable_dirac (by simp)).smul_measure hfinite
  · apply Integrable.add_measure
    all_goals exact (integrable_dirac (by simp)).smul_measure hfinite
  · rw [upperLaw, integral_add_measure]
    · norm_num [integral_smul_measure, integral_dirac]
    · exact (integrable_dirac (by simp)).smul_measure hfinite
    · exact (integrable_dirac (by simp)).smul_measure hfinite
  · rw [upperLaw, integral_add_measure]
    · norm_num [integral_smul_measure, integral_dirac]
    · exact (integrable_dirac (by simp)).smul_measure hfinite
    · exact (integrable_dirac (by simp)).smul_measure hfinite

theorem hermitian_trace_sq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    Complex.re (Matrix.trace (A * A)) = ∑ i, (hA.eigenvalues i) ^ 2 := by
  have e : A = (↑hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (↑hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    exact hA.spectral_theorem
  let U := (↑hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let D := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hU : Uᴴ * U = 1 := by
    exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have eq : A * A = U * (D * D) * Uᴴ := by
    conv_lhs => rw [e]
    change (U * D * Uᴴ) * (U * D * Uᴴ) = _
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, one_mul]
  rw [eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, one_mul,
    Matrix.diagonal_mul_diagonal]
  simp [Matrix.trace, Complex.re_sum, ← pow_two, ← Complex.ofReal_pow]

theorem trace_entries {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hSize : ∀ i j, ‖A i j‖ = 1) :
    Complex.re (Matrix.trace (A * A)) = (n : ℝ) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  have hentry i j : (A i j * A j i).re = 1 := by
    have h := congrFun (congrFun hA.eq j) i
    change star (A i j) = A j i at h
    rw [← h, Complex.star_def, Complex.mul_conj]
    simp [Complex.normSq_eq_norm_sq, hSize]
  simp [hentry, pow_two]

abbrev Sample (n : ℕ) := (Fin n → ℝ) × (CDYWignerLogEnergy.UpperIndex n → ℂ)

noncomputable def sampleLaw (n : ℕ) : Measure (Sample n) :=
  (Measure.pi (fun _ : Fin n => diagLaw)).prod
    (Measure.pi (fun _ : CDYWignerLogEnergy.UpperIndex n => upperLaw))

def sampleSupport (n : ℕ) : Set (Sample n) :=
  (Set.pi Set.univ fun _ : Fin n => ({1} : Set ℝ)) ×ˢ
    (Set.pi Set.univ fun _ : CDYWignerLogEnergy.UpperIndex n => ({1, -1} : Set ℂ))

theorem support_countable (n : ℕ) : (sampleSupport n).Countable := by
  apply Set.Countable.prod
  · apply (Set.countable_pi (s := fun _ : Fin n => ({1} : Set ℝ))
      fun _ => Set.countable_singleton _).mono
    exact fun _ h i => h i (Set.mem_univ _)
  · apply (Set.countable_pi (s := fun _ : CDYWignerLogEnergy.UpperIndex n =>
      ({1, -1} : Set ℂ)) fun _ => (Set.countable_singleton (-1 : ℂ)).insert 1).mono
    exact fun _ h i => h i (Set.mem_univ _)

theorem sampleLaw_prob (n : ℕ) : IsProbabilityMeasure (sampleLaw n) := by
  haveI : IsProbabilityMeasure diagLaw := ⟨entryLaws.1⟩
  haveI : IsProbabilityMeasure upperLaw := ⟨entryLaws.2.2.1⟩
  unfold sampleLaw
  infer_instance

theorem sample_ae_in_support (n : ℕ) : ∀ᵐ s ∂sampleLaw n, s ∈ sampleSupport n := by
  haveI := sampleLaw_prob n
  haveI : IsProbabilityMeasure diagLaw := ⟨entryLaws.1⟩
  haveI : IsProbabilityMeasure upperLaw := ⟨entryLaws.2.2.1⟩
  apply (mem_ae_iff_prob_eq_one (support_countable n).measurableSet).2
  have hUpper : upperLaw ({1, -1} : Set ℂ) = 1 := by
    have h1 : (1 : ℂ) ∈ ({1, -1} : Set ℂ) := by simp
    have h2 : (-1 : ℂ) ∈ ({1, -1} : Set ℂ) := by simp
    calc
      upperLaw ({1, -1} : Set ℂ) = upperLaw Set.univ := by
        simp [upperLaw, Measure.add_apply, Measure.smul_apply,
          Measure.dirac_apply_of_mem h1, Measure.dirac_apply_of_mem h2]
      _ = 1 := entryLaws.2.2.1
  simp [sampleLaw, sampleSupport, Measure.prod_prod, Measure.pi_pi, diagLaw, hUpper]

theorem sample_ae_measurable (n : ℕ) {β : Type*} [MeasurableSpace β] (default : β)
    (g : Sample n → β) : AEMeasurable g (sampleLaw n) := by
  classical
  let g' : Sample n → β := fun s => if s ∈ sampleSupport n then g s else default
  have hmeas : Measurable g' := by
    apply (measurable_const : Measurable (fun _ : Sample n => default)).measurable_of_countable_ne
    apply (support_countable n).mono
    intro s hs
    by_contra h
    exact hs (by simp [g', h])
  apply hmeas.aemeasurable.congr
  filter_upwards [sample_ae_in_support n] with s hs
  simp [g', hs]

theorem norm_matrix_supported (n : ℕ) (s : Sample n) (h : s ∈ sampleSupport n)
    (i j : Fin n) : ‖CDYWignerLogEnergy.matrix s.1 s.2 i j‖ = 1 := by
  have hD (i : Fin n) : s.1 i = 1 := by
    exact h.1 i (Set.mem_univ _)
  have hU (i : CDYWignerLogEnergy.UpperIndex n) : s.2 i = 1 ∨ s.2 i = -1 := by
    simpa using h.2 i (Set.mem_univ _)
  unfold CDYWignerLogEnergy.matrix
  split
  · rename_i hij
    rcases hU ⟨(i, j), hij⟩ with h | h <;> simp [h]
  · split
    · rename_i hji
      rcases hU ⟨(j, i), hji⟩ with h | h <;> simp [h]
    · simp [hD]

theorem empirical_moment_one {n : ℕ} (hn : 0 < n) (s : Sample n)
    (h : s ∈ sampleSupport n) :
    CDYWignerLogEnergy.secondMoment (CDYWignerLogEnergy.empiricalSpectralMeasure n s.1 s.2)
      = 1 := by
  let val := (CDYWignerLogEnergy.matrix_isHermitian s.1 s.2).eigenvalues
  have hH := CDYWignerLogEnergy.matrix_isHermitian s.1 s.2
  have hTrace : ∑ i, (val i) ^ 2 = (n : ℝ) ^ 2 :=
    (hermitian_trace_sq hH).symm.trans (trace_entries hH (norm_matrix_supported n s h))
  have hR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt hR.le
  have hSum : ∑ i, (val i / Real.sqrt (n : ℝ)) ^ 2 = n := by
    simp_rw [div_pow, hs]
    rw [← Finset.sum_div, hTrace]
    field_simp
  unfold CDYWignerLogEnergy.secondMoment CDYWignerLogEnergy.empiricalSpectralMeasure
  rw [lintegral_smul_measure, lintegral_finsetSum_measure]
  simp only [lintegral_dirac, smul_eq_mul]
  change (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ENNReal.ofReal ((val i / Real.sqrt (n : ℝ)) ^ 2) = 1
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _), hSum,
    ENNReal.ofReal_natCast, ENNReal.inv_mul_cancel]
  · exact_mod_cast hn.ne'
  · simp

theorem mean_moment_one {n : ℕ} (hn : 0 < n) :
    CDYWignerLogEnergy.secondMoment (CDYWignerLogEnergy.meanSpectralMeasure n diagLaw upperLaw)
      = 1 := by
  haveI := sampleLaw_prob n
  unfold CDYWignerLogEnergy.secondMoment CDYWignerLogEnergy.meanSpectralMeasure
  change (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(sampleLaw n).bind
      (fun s => CDYWignerLogEnergy.empiricalSpectralMeasure n s.1 s.2)) = 1
  rw [Measure.lintegral_bind (sample_ae_measurable n 0 _) (by fun_prop)]
  calc
    _ = ∫⁻ (_ : Sample n), (1 : ℝ≥0∞) ∂sampleLaw n := by
      apply lintegral_congr_ae
      filter_upwards [sample_ae_in_support n] with s hs
      exact empirical_moment_one hn s hs
    _ = 1 := by simp

noncomputable def allOnesSample (n : ℕ) : Sample n := (fun _ => 1, fun _ => 1)

theorem sample_has_atom (n : ℕ) : 0 < sampleLaw n {allOnesSample n} := by
  haveI : IsFiniteMeasure upperLaw := upperLaw_finite
  haveI : IsProbabilityMeasure diagLaw := ⟨entryLaws.1⟩
  have hUpper : 0 < upperLaw ({1} : Set ℂ) := by
    rw [upperLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
    simp [Measure.dirac_apply']
  have hp : ({allOnesSample n} : Set (Sample n)) =
      ({(fun _ : Fin n => (1 : ℝ))} : Set (Fin n → ℝ)) ×ˢ
        ({(fun _ : CDYWignerLogEnergy.UpperIndex n => (1 : ℂ))} :
          Set (CDYWignerLogEnergy.UpperIndex n → ℂ)) := by
    ext s
    simp [allOnesSample, Prod.ext_iff]
  rw [hp, sampleLaw, Measure.prod_prod, Measure.pi_singleton, Measure.pi_singleton]
  simp [diagLaw]
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ hUpper.ne')

theorem empirical_of_sample_has_atom {n : ℕ} (hn : 0 < n) (s : Sample n) :
    ∃ x : ℝ, 0 < CDYWignerLogEnergy.empiricalSpectralMeasure n s.1 s.2 {x} := by
  let z : Fin n := ⟨0, hn⟩
  let v := fun i : Fin n =>
    (CDYWignerLogEnergy.matrix_isHermitian s.1 s.2).eigenvalues i / Real.sqrt (n : ℝ)
  refine ⟨v z, ?_⟩
  change 0 < ((n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (v i)) {v z}
  rw [Measure.smul_apply]
  have hi : (Measure.dirac (v z)) {v z} ≤ (∑ i, Measure.dirac (v i)) {v z} := by
    rw [Measure.finsetSum_apply]
    exact Finset.single_le_sum (f := fun i : Fin n => (Measure.dirac (v i)) {v z}) (fun _ _ => zero_le) (Finset.mem_univ z)
  have hV : 0 < (∑ i, Measure.dirac (v i)) {v z} := by
    simpa using (zero_lt_one : (0 : ℝ≥0∞) < 1).trans_le (by simpa using hi)
  exact ENNReal.mul_pos (by simp) hV.ne'

theorem mean_has_atom {n : ℕ} (hn : 0 < n) :
    ∃ x : ℝ, 0 < CDYWignerLogEnergy.meanSpectralMeasure n diagLaw upperLaw {x} := by
  obtain ⟨x, hx⟩ := empirical_of_sample_has_atom hn (allOnesSample n)
  refine ⟨x, ?_⟩
  change 0 < (sampleLaw n).bind
    (fun s => CDYWignerLogEnergy.empiricalSpectralMeasure n s.1 s.2) {x}
  rw [Measure.bind_apply (measurableSet_singleton _) (sample_ae_measurable n 0 _)]
  let F := fun s : Sample n => CDYWignerLogEnergy.empiricalSpectralMeasure n s.1 s.2 {x}
  have hb : (∫⁻ s, ({allOnesSample n} : Set (Sample n)).indicator
      (fun _ => F (allOnesSample n)) s ∂sampleLaw n) ≤ ∫⁻ s, F s ∂sampleLaw n := by
    apply lintegral_mono
    intro s
    by_cases hs : s = allOnesSample n
    · subst s
      simp
    · simp [hs]
  rw [lintegral_indicator_const (measurableSet_singleton _)] at hb
  exact (ENNReal.mul_pos hx.ne' (sample_has_atom n).ne').trans_le hb

theorem positiveEnergy_atom {μ : Measure ℝ} {x : ℝ} (h : 0 < μ {x}) :
    (∫⁻ u, ∫⁻ v, CDYWignerLogEnergy.logPositiveKernel u v ∂μ ∂μ) = ∞ := by
  let K := CDYWignerLogEnergy.logPositiveKernel
  have hInner : ∫⁻ y, K x y ∂μ = ∞ := by
    have hle : (∫⁻ y, ({x} : Set ℝ).indicator (fun _ => (∞ : ℝ≥0∞)) y ∂μ) ≤
        ∫⁻ y, K x y ∂μ := by
      apply lintegral_mono
      intro y
      by_cases hy : y = x
      · subst y
        simp [K, CDYWignerLogEnergy.logPositiveKernel]
      · simp [hy]
    rw [lintegral_indicator_const (measurableSet_singleton _), ENNReal.top_mul h.ne'] at hle
    exact top_unique hle
  have hle : (∫⁻ y, ({x} : Set ℝ).indicator (fun _ => (∞ : ℝ≥0∞)) y ∂μ) ≤
      ∫⁻ u, ∫⁻ v, K u v ∂μ ∂μ := by
    apply lintegral_mono
    intro u
    by_cases hu : u = x
    · subst u
      simp [hInner]
    · simp [hu]
  rw [lintegral_indicator_const (measurableSet_singleton _), ENNReal.top_mul h.ne'] at hle
  exact top_unique hle

theorem negativeKernel_le (x y : ℝ) :
    CDYWignerLogEnergy.logNegativeKernel x y ≤ ENNReal.ofReal (x ^ 2) + ENNReal.ofReal (y ^ 2) := by
  by_cases h : x = y
  · simp [CDYWignerLogEnergy.logNegativeKernel, h]
  · have hp : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr h)
    have hb : |x - y| - 1 ≤ x ^ 2 + y ^ 2 := by
      nlinarith [sq_nonneg (|x - y| - 1), sq_nonneg (x + y), sq_abs (x - y)]
    have hl := (Real.log_le_sub_one_of_pos hp).trans hb
    rw [CDYWignerLogEnergy.logNegativeKernel, if_neg h, one_div, Real.log_inv, neg_neg,
      ← ENNReal.ofReal_add (sq_nonneg x) (sq_nonneg y)]
    exact ENNReal.ofReal_le_ofReal (max_le hl (by positivity))

theorem negativeEnergy_lt_top {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : CDYWignerLogEnergy.secondMoment μ < ∞) :
    (∫⁻ x, ∫⁻ y, CDYWignerLogEnergy.logNegativeKernel x y ∂μ ∂μ) < ∞ := by
  have hh := ENNReal.add_lt_top.mpr ⟨h, h⟩
  refine lt_of_le_of_lt ?_ hh
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (x ^ 2) + CDYWignerLogEnergy.secondMoment μ ∂μ := by
      apply lintegral_mono
      intro x
      have hl := lintegral_mono (μ := μ) (negativeKernel_le x)
      rw [lintegral_add_left measurable_const, lintegral_const] at hl
      simpa [CDYWignerLogEnergy.secondMoment] using hl
    _ = _ := by
      rw [lintegral_add_right _ measurable_const, lintegral_const]
      simp [CDYWignerLogEnergy.secondMoment]

theorem mean_isProbability {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (CDYWignerLogEnergy.meanSpectralMeasure n diagLaw upperLaw) := by
  haveI := sampleLaw_prob n
  constructor
  unfold CDYWignerLogEnergy.meanSpectralMeasure
  change (sampleLaw n).bind
    (fun s => CDYWignerLogEnergy.empiricalSpectralMeasure n s.1 s.2) Set.univ = 1
  rw [Measure.bind_apply MeasurableSet.univ (sample_ae_measurable n 0 _)]
  have hEmp (s : Sample n) :
      CDYWignerLogEnergy.empiricalSpectralMeasure n s.1 s.2 Set.univ = 1 := by
    simp only [CDYWignerLogEnergy.empiricalSpectralMeasure, Measure.smul_apply, smul_eq_mul,
      Measure.finset_sum_apply, Measure.dirac_apply_of_mem (Set.mem_univ _)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one, ENNReal.inv_mul_cancel]
    · exact_mod_cast hn.ne'
    · simp
  simp [hEmp]

theorem mean_energy_top {n : ℕ} (hn : 0 < n) :
    CDYWignerLogEnergy.penalizedEnergy
      (CDYWignerLogEnergy.meanSpectralMeasure n diagLaw upperLaw) = ⊤ := by
  let μ := CDYWignerLogEnergy.meanSpectralMeasure n diagLaw upperLaw
  obtain ⟨x, hx⟩ := mean_has_atom hn
  haveI : IsProbabilityMeasure μ := mean_isProbability hn
  have hPos := positiveEnergy_atom hx
  have hNeg := negativeEnergy_lt_top (μ := μ) ((mean_moment_one hn).symm ▸ ENNReal.one_lt_top)
  unfold CDYWignerLogEnergy.penalizedEnergy CDYWignerLogEnergy.logarithmicEnergy
  change ((∫⁻ x, ∫⁻ y, CDYWignerLogEnergy.logPositiveKernel x y ∂μ ∂μ : EReal) -
    (∫⁻ x, ∫⁻ y, CDYWignerLogEnergy.logNegativeKernel x y ∂μ ∂μ : EReal)) +
      ENNReal.toEReal (CDYWignerLogEnergy.secondMoment μ / 2) = ⊤
  rw [hPos]
  simp [EReal.top_sub, hNeg.ne]

noncomputable def semiDensity (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (max (4 - x ^ 2) 0) / (2 * Real.pi))

theorem semicircle_le_interval :
    CDYWignerLogEnergy.semicircle ≤ volume.restrict (Set.Icc (-2 : ℝ) 2) := by
  change volume.withDensity semiDensity ≤ _
  rw [← withDensity_indicator_one measurableSet_Icc]
  apply withDensity_mono
  filter_upwards with x
  by_cases hx : x ∈ Set.Icc (-2 : ℝ) 2
  · rw [Set.indicator_of_mem hx]
    change semiDensity x ≤ 1
    rw [semiDensity, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hs : Real.sqrt (max (4 - x ^ 2) 0) ≤ 2 := by
      have h4 : max (4 - x ^ 2) 0 ≤ 4 := max_le (by nlinarith) (by norm_num)
      calc
        _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt h4
        _ = 2 := by norm_num
    have hp : 3 < Real.pi := Real.pi_gt_three
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).2
    linarith
  · have hx' : 4 ≤ x ^ 2 := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hx
      rcases hx with hx | hx <;> nlinarith
    simp [Set.indicator_of_notMem hx, semiDensity, max_eq_right (by linarith : 4 - x ^ 2 ≤ 0)]

theorem semi_moment_finite :
    CDYWignerLogEnergy.secondMoment CDYWignerLogEnergy.semicircle < ∞ := by
  unfold CDYWignerLogEnergy.secondMoment
  have hb : (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂CDYWignerLogEnergy.semicircle) ≤
      ∫⁻ (_ : ℝ), (4 : ℝ≥0∞) ∂volume.restrict (Set.Icc (-2 : ℝ) 2) := by
    refine (lintegral_mono' semicircle_le_interval (le_refl _)).trans ?_
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with x hx
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by rcases hx with ⟨h1,h2⟩; nlinarith)
  apply lt_of_le_of_lt hb
  simp [lintegral_const, Measure.restrict_apply, Real.volume_Icc, ENNReal.mul_lt_top]

noncomputable def logMajorant (x : ℝ) : ℝ≥0∞ :=
  (Set.Icc (-1 : ℝ) 1).indicator (fun t : ℝ => ENNReal.ofReal |Real.log t|) x

theorem logMajorant_finite : (∫⁻ x, logMajorant x) < ∞ := by
  change (∫⁻ x, (Set.Icc (-1 : ℝ) 1).indicator (fun y => ENNReal.ofReal |Real.log y|) x) < ∞
  rw [lintegral_indicator measurableSet_Icc]
  have hI : IntegrableOn Real.log (Set.Icc (-1 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp intervalIntegral.intervalIntegrable_log'
  simpa only [HasFiniteIntegral, Real.enorm_eq_ofReal_abs] using hI.hasFiniteIntegral

theorem semi_positive_inner (x : ℝ) :
    (∫⁻ y, CDYWignerLogEnergy.logPositiveKernel x y ∂CDYWignerLogEnergy.semicircle) ≤
      ∫⁻ y, logMajorant y := by
  have hμ : CDYWignerLogEnergy.semicircle ≤ (volume : Measure ℝ) :=
    semicircle_le_interval.trans Measure.restrict_le_self
  refine (lintegral_mono' hμ (le_refl _)).trans ?_
  have hb : (∫⁻ y, CDYWignerLogEnergy.logPositiveKernel x y) ≤
      ∫⁻ y, logMajorant (y - x) := by
    apply lintegral_mono_ae
    have hNe : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ x := by
      simp [ae_iff, Real.volume_singleton]
    filter_upwards [hNe] with y hy
    rw [CDYWignerLogEnergy.logPositiveKernel, ite_eq_right (Ne.symm hy), one_div,
      Real.log_inv, abs_sub_comm, Real.log_abs]
    by_cases hb : y - x ∈ Set.Icc (-1 : ℝ) 1
    · rw [logMajorant, Set.indicator_of_mem hb]
      exact ENNReal.ofReal_le_ofReal (max_le (neg_le_abs _) (abs_nonneg _))
    · rw [logMajorant, Set.indicator_of_notMem hb]
      have hAbs : 1 ≤ |y - x| := by
        rw [Set.mem_Icc, not_and_or, not_le] at hb
        rcases hb with h | h
        · linarith [neg_le_abs (y - x)]
        · linarith [le_abs_self (y - x)]
      simp [max_eq_right (neg_nonpos.mpr (Real.log_abs _ ▸ Real.log_nonneg hAbs))]
  exact hb.trans (lintegral_sub_right_eq_self logMajorant x).le

theorem semi_energy_ne_top :
    CDYWignerLogEnergy.penalizedEnergy CDYWignerLogEnergy.semicircle ≠ ⊤ := by
  have hMeasure : CDYWignerLogEnergy.semicircle Set.univ < ∞ := by
    apply lt_of_le_of_lt (semicircle_le_interval Set.univ)
    simp [Measure.restrict_apply, Real.volume_Icc]
  have hPos :
      (∫⁻ x, ∫⁻ y, CDYWignerLogEnergy.logPositiveKernel x y ∂CDYWignerLogEnergy.semicircle
        ∂CDYWignerLogEnergy.semicircle) < ∞ := by
    refine (lintegral_mono semi_positive_inner).trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top logMajorant_finite hMeasure
  have hNeg : (0 : EReal) ≤
      ((∫⁻ x, ∫⁻ y, CDYWignerLogEnergy.logNegativeKernel x y ∂CDYWignerLogEnergy.semicircle
        ∂CDYWignerLogEnergy.semicircle) : EReal) := EReal.coe_ennreal_nonneg _
  have hLog : CDYWignerLogEnergy.logarithmicEnergy CDYWignerLogEnergy.semicircle ≠ ⊤ := by
    apply ne_of_lt
    unfold CDYWignerLogEnergy.logarithmicEnergy
    refine lt_of_le_of_lt (by simpa using EReal.sub_le_sub (le_refl _) hNeg) ?_
    exact lt_top_iff_ne_top.mpr (fun h => hPos.ne (EReal.coe_ennreal_eq_top_iff.mp h))
  have hMoment : CDYWignerLogEnergy.secondMoment CDYWignerLogEnergy.semicircle / 2 < ∞ :=
    ENNReal.div_lt_top semi_moment_finite.ne (by norm_num)
  exact EReal.add_ne_top hLog (by simpa using hMoment.ne)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hlim := (h diagLaw upperLaw entryLaws (fun n => mean_moment_one n.succ_pos)).2
  have topLim : Tendsto (fun n : ℕ =>
      CDYWignerLogEnergy.penalizedEnergy (CDYWignerLogEnergy.meanSpectralMeasure (n + 1)
        diagLaw upperLaw)) atTop (nhds ⊤) := by
    simp_rw [mean_energy_top (Nat.succ_pos _)]
    exact tendsto_const_nhds
  exact semi_energy_ne_top (tendsto_nhds_unique hlim topLim)
