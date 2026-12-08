-- Prove2me | Theorems.hex_da.hex_da.Thm_JencovaRuskai_appendix_eq_72
-- name    : JencovaRuskai.appendix_eq_72
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:45.06496+00:00
-- url     : https://prove2.me/theorems/dadaa921-9422-5f8f-b7e6-f0b71c2f8065
-- title:
--   Appendix A, Eq. (72): joint convexity and subadditivity of $(A,B,X)\mapsto\operatorname{Tr}X^*(L_A+tR_B)^{-1}(X)$
-- statement:
--   For $t\ge0$ the map $(A,B,X)\mapsto\operatorname{Tr}X^*(L_A+tR_B)^{-1}(X)$, $A,B$ positive definite and $X\in M_d$ arbitrary, is jointly convex; and for every finite family $(A_j,B_j,X_j)$ with $A_j,B_j$ positive definite,
--   $$\operatorname{Tr}\Big(\sum_jX_j\Big)^*\frac1{L_{\sum_jA_j}+tR_{\sum_jB_j}}\Big(\sum_jX_j\Big)\le\sum_j\operatorname{Tr}X_j^*\frac1{L_{A_j}+tR_{B_j}}(X_j).\qquad(72)$$
--   Here $L_A+tR_B$ is the invertible linear map $X\mapsto AX+tXB$ of $M_d$.
--
--   Differences from the source:
--   - reading: joint convexity "when A, B > 0 and t > 0" (first sentence) and (72) "for any t ≥ 0" → both clauses for every t ≥ 0; reason: the proof works verbatim for t ≥ 0, which covers both printed ranges
--   - encoding: M_d (and H_1, H_2, H_3) of dimension ≥ 1 → Matrix n n ℂ over a nonempty finite index type (`[Nonempty n]`); reason: n ≃ Fin d; the same matrices
--   - encoding: a finite family A_1, …, A_m (m ≥ 1) and sums over j → functions on a nonempty finite index type ι and Finset sums; reason: ι ≃ Fin m; the same families
--   - encoding: traces of products such as Tr K*A^pKB^{1−p}, Tr KK*A log A (real numbers) → the real part of Matrix.trace; reason: on the stated domain these traces are real, so taking the real part changes no value
--   - encoding: (L_A + tR_B)^{−1} → Ring.inverse in the ring of linear maps of M_d; reason: L_A + tR_B is invertible for A, B positive definite and t ≥ 0, so no default value occurs
-- source:
--   Jenčová, Ruskai, A Unified Treatment of Convexity of Relative Entropy and Related Trace Functions, with Conditions for Equality, arXiv:0903.2895v4, Appendix A, Eq. (72) (key Schwarz inequality), p. 22

import Mathlib
import Definitions.hex_e3.hex_1b.Def_JencovaRuskai_MatrixCalculus

set_option autoImplicit false

open Matrix
open scoped ComplexOrder Kronecker

namespace JencovaRuskai

/-- arXiv:0903.2895v4, Appendix A, Eq. (72), p. 22 (PDF 47): the key Schwarz inequality.
For `t ≥ 0` the map `(A, B, X) ↦ Tr X* (L_A + t R_B)⁻¹ (X)` is jointly convex on
`{A, B positive definite, X ∈ M_d}`, and (its degree-one homogeneous form, Eq. (72)) for every
finite family `(A_j, B_j, X_j)` with `A_j, B_j` positive definite,
`Tr (Σ X_j)* (L_{Σ A_j} + t R_{Σ B_j})⁻¹ (Σ X_j) ≤ Σ_j Tr X_j* (L_{A_j} + t R_{B_j})⁻¹ (X_j)`.
`L_A + tR_B : X ↦ AX + tXB` is invertible on `M_d` for `A, B` positive definite and `t ≥ 0`;
the traces are real (real parts taken). -/
theorem appendix_eq_72 {n ι : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι] [Nonempty ι] :
    (∀ t : ℝ, 0 ≤ t → ∀ A B X : ι → Matrix n n ℂ, (∀ j, (A j).PosDef) → (∀ j, (B j).PosDef) →
      schwarzForm (∑ j, A j) (∑ j, B j) (∑ j, X j) t ≤ ∑ j, schwarzForm (A j) (B j) (X j) t) ∧
    (∀ t : ℝ, 0 ≤ t →
      ConvexOn ℝ {x : Matrix n n ℂ × Matrix n n ℂ × Matrix n n ℂ | x.1.PosDef ∧ x.2.1.PosDef}
        (fun x => schwarzForm x.1 x.2.1 x.2.2 t)) := by sorry

end JencovaRuskai
