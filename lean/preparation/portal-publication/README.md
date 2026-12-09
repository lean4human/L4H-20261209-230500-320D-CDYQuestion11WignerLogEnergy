# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Logarithmic energy monotonicity for Wigner matrices (Chafaï–Dadoun–Youssef, Question 1.1)

## Original statement

    For each $n\ge 1$, let $M_n$ be a Hermitian Wigner matrix with the entry laws specified below. If $\lambda_1,\ldots,\lambda_n$ are the eigenvalues of $M_n/\sqrt n$, counted with algebraic multiplicity, write $\mu_n=\frac1n\sum_{i=1}^n\delta_{\lambda_i}$ and $\bar\mu_n=\mathbb E[\mu_n]$.
    
    For a probability measure $\nu$ on $\mathbb R$ with finite second moment, define
    $$
    \mathcal E^{(2)}_1(\nu)
    =\iint_{\mathbb R^2}\log\frac{1}{|x-y|}\,d\nu(x)\,d\nu(y)
    +\frac12\int_{\mathbb R}x^2\,d\nu(x).
    $$
    The kernel is $+\infty$ on the diagonal and the energy takes values in $(-\infty,+\infty]$. Let $\mu_{\mathrm{sc}}$ be the semicircle law with density $\frac1{2\pi}\sqrt{\max(4-x^2,0)}$ on $\mathbb R$.
    
    For every such pair of entry laws, is it true that
    $$
    \mathcal E^{(2)}_1(\bar\mu_{n+1})\le \mathcal E^{(2)}_1(\bar\mu_n)
    \quad\text{for every }n\ge 1,
    \qquad
    \lim_{n\to\infty}\mathcal E^{(2)}_1(\bar\mu_n)
    =\mathcal E^{(2)}_1(\mu_{\mathrm{sc}})?
    $$

## Source or original work

    Djalil Chafaï, Benjamin Dadoun, and Pierre Youssef, Monotonicity of the Logarithmic Energy for Random Matrices, arXiv:2212.06090v2, 8 April 2024. DOI 10.1142/S2010326324500084. §1, Question 1.1, printed and PDF p. 2.

## Definitions and assumptions

    Use one fixed probability law on $\mathbb C$ for the strictly upper-triangular entries, with mean zero and second moment $\mathbb E|\xi|^2=1$. Use one fixed real diagonal law with finite second moment. At each dimension the strictly upper-triangular entries and the diagonal entries are all independent, with the entries in each group having the common law specified for that group. The strictly lower-triangular entries are the complex conjugates of the corresponding strictly upper-triangular entries. Assume $\int_{\mathbb R}x^2\,d\bar\mu_n(x)=1$ for every $n\ge 1$.
