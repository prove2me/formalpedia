-- Prove2me | Theorems.hex_b0.hex_69.Thm_XYSort_schur_inverse_approximation
-- name    : XYSort.schur_inverse_approximation
-- status  : Proved
-- author  : @orz
-- created : 2026-12-15T21:19:41.8486+00:00
-- url     : https://prove2.me/theorems/b0698b33-3530-5bd6-a9d0-9340a7219322
-- title:
--   Numerical accuracy of recursive Schur inversion (Claim A.1)
-- statement:
--   Let $M$ be a real symmetric positive definite matrix of order $d$ with $\|M\|,\|M^{-1}\|\le2^h$ in the Euclidean operator norm. Let $a,h,u$ be nonnegative integers, where $a$ is the target accuracy and $u$ is a lower bound on the working precision. Put $g=\lceil\log_2 d\rceil$, with $g=0$ for the empty matrix.
--
--   Let $Q$ be the result of the recursive block inversion procedure with common working precision $b$. Then
--
--   $$u\le b\le u+16(a+h+1)(g+1)^2,\qquad Q^\top=Q,$$
--   $$\|Q-M^{-1}\|\le 2^{-a},\qquad 2^b Q\in\mathbb Z^{d\times d}.$$
--
--   The procedure rounds the second recursive input as well as each returned matrix. This result justifies its accuracy when used to compute weighted least-squares projections. It concerns the arithmetic result and the choice of precision.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, p. 22, Appendix A.5, Claim A.1. This theorem proves the numerical guarantee of the specified recursive algorithm, including symmetry and the working grid. The bit-operation time bound is separate. The spectral hypotheses are stated using the Euclidean operator norms of the matrix and its inverse.

import Definitions.hex_e9.hex_d3.Def_XYSchur

open Matrix XYSort.Schur
open scoped Matrix.Norms.L2Operator

theorem XYSort.schur_inverse_approximation {d : ℕ} (a h input : ℕ) (M : Square d) (pd : M.PosDef)
    (norm : ‖M‖ ≤ (2:ℝ)^h) (inv : ‖M⁻¹‖ ≤ (2:ℝ)^h) :
    let b := dyadicBits d a h input
    let Q := solve a h input M
    input ≤ b ∧ b ≤ input + 16*(a+h+1)*(depth d+1)^2 ∧
    Qᵀ = Q ∧ ‖Q-M⁻¹‖ ≤ 1/(2:ℝ)^a ∧
    ∃ Z : Matrix (Fin d) (Fin d) ℤ, ∀ i j, Q i j = (Z i j:ℝ)/2^b := by sorry
