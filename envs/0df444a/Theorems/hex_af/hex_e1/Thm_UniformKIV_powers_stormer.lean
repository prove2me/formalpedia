-- Prove2me | Theorems.hex_af.hex_e1.Thm_UniformKIV_powers_stormer
-- name    : UniformKIV.powers_stormer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:37:14.627897+00:00
-- url     : https://prove2.me/theorems/afe19845-d266-5042-b06a-2e02b8e3818f
-- title:
--   Powers–Størmer inequality for real positive semidefinite matrices
-- statement:
--   Let $A$ and $B$ be $m\times m$ real, symmetric, positive semidefinite matrices, and let $A^{1/2}$, $B^{1/2}$ be their positive semidefinite square roots. Write $\|M\|_{HS}=(\sum_{i,j}M_{ij}^2)^{1/2}$ for the Hilbert–Schmidt (Frobenius) norm. Then
--
--   $$\|A^{1/2}-B^{1/2}\|_{HS}^2\le m^{1/2}\,\|A-B\|_{HS},\qquad\text{equivalently}\qquad \|A^{1/2}-B^{1/2}\|_{HS}\le m^{1/4}\|A-B\|_{HS}^{1/2}.$$
--
--   The inequality says that the matrix square root is Hölder continuous of order $1/2$ on the positive semidefinite cone, with a dimension factor $m^{1/4}$. In the bootstrap coupling it converts an estimate of the covariance error $\|\hat\Sigma-\Sigma\|_{HS}$ into a bound on the distance between the Gaussian vectors $\hat\Sigma^{1/2}g$ and $\Sigma^{1/2}g$ driven by the same standard Gaussian $g$.
--
--   **Formalization Note.** The index set is an arbitrary finite type with $m$ elements, positive semidefiniteness is `Matrix.PosSemidef` (which includes symmetry), the square root is Mathlib's `CFC.sqrt`, and the statement is the squared form with both norms written as sums of squared entries.
-- source:
--   Singh and Vijaykumar, Kernel ridge regression inference, arXiv:2302.06578v4, https://arxiv.org/abs/2302.06578, Appendix E, Lemma E.4 (Powers–Størmer inequality, p. 54; cf. Wihler 2009, Theorem 1.1); used in the proof of Proposition B.1, step 2 (p. 46).

import Mathlib

open scoped MatrixOrder

theorem UniformKIV.powers_stormer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∑ i, ∑ j, (CFC.sqrt A i j - CFC.sqrt B i j) ^ 2 ≤
      Real.sqrt (Fintype.card ι) * Real.sqrt (∑ i, ∑ j, (A i j - B i j) ^ 2) := by sorry
