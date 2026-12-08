-- Prove2me | Theorems.hex_70.hex_42.Thm_HarrowNielsenRobust_proposition_1
-- name    : HarrowNielsenRobust.proposition_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:09.382268+00:00
-- url     : https://prove2.me/theorems/7042cb25-edd7-545e-955e-6f948dc151c9
-- title:
--   Proposition 1 (corrected: $\operatorname{tr}U^\dagger U=\operatorname{tr}V^\dagger V=d_Ad_B$, e.g. $U,V$ unitary) — $2(1-\sum_ju_jv_j/(d_Ad_B))\le\|U-V\|^2$
-- statement:
--   Let $U$ and $V$ be operators on $AB$ with $\operatorname{tr}(U^\dagger U)=\operatorname{tr}(V^\dagger V)=d_Ad_B$ (for instance unitaries), with operator-Schmidt coefficients ordered decreasingly, $u_1\ge u_2\ge\dots$ and $v_1\ge v_2\ge\dots$. Then
--   $$2\Big(1-\frac{\sum_ju_jv_j}{d_Ad_B}\Big)\le\|U-V\|^2\qquad(8)$$
--   with $\|\cdot\|$ the operator norm.
--
--   Differences from the source:
--   - correction: U and V operators on AB → U and V operators on AB with tr(U†U) = tr(V†V) = d_A d_B (every unitary qualifies); reason: as printed U = V = 0 gives 2 ≤ 0; the paper announces a continuity result "of a unitary operator" (p. 2), the remark after (8) uses tr(U†U) = tr(V†V) = d_A d_B, and the proof uses ‖ψ(U)‖ = ‖ψ(V)‖ = 1, which is exactly tr(U†U) = tr(V†V) = d_A d_B; the Lean keeps every operator for which the paper's proof applies
--   - encoding: Σ_j u_j v_j → Σ over j < d_A² of opSchmidt U j * opSchmidt V j; reason: at most d_A² coefficients are nonzero; the padded zeros contribute nothing
--   - encoding: Schmidt coefficients u_1 ≥ u_2 ≥ … ≥ 0 → opSchmidt U j: singular values of the realigned coefficient matrix, sorted decreasingly, padded with zeros (index 0 = u_1); reason: the construction of Eq. (2) (p. 2); padding gives u_2 = 0 for Schmidt rank 1
--   - encoding: systems A, B of dimensions d_A, d_B ≥ 1 (p. 2) → finite nonempty index types a, b with d_A = card a, d_B = card b; reason: every finite-dimensional system is ℂ^n for a finite basis; nonemptiness is the standing assumption d ≥ 1 (excludes only the degenerate zero-dimensional case)
-- source:
--   arXiv:quant-ph/0301108v1, Proposition 1, p. 2

import Mathlib
import Definitions.hex_de.hex_d9.Def_HarrowNielsenRobust_Basic

set_option autoImplicit false

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

/-- Proposition 1, arXiv:quant-ph/0301108v1, p. 2 (corrected: `tr(U†U) = tr(V†V) = d_A d_B`, e.g.
`U`, `V` unitary). For operators `U`, `V` on `A ⊗ B` normalized so that `tr(U†U) = tr(V†V) = d_A d_B`
(every unitary is), with operator-Schmidt coefficients `u_1 ≥ u_2 ≥ …` and `v_1 ≥ v_2 ≥ …`,
`2 (1 − ∑_j u_j v_j/(d_A d_B)) ≤ ‖U − V‖²` (operator norm). -/
theorem proposition_1 {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b]
    (U V : Matrix (a × b) (a × b) ℂ)
    (hU : (Uᴴ * U).trace = (Fintype.card a : ℂ) * Fintype.card b)
    (hV : (Vᴴ * V).trace = (Fintype.card a : ℂ) * Fintype.card b) :
    2 * (1 - (∑ j ∈ Finset.range (Fintype.card a * Fintype.card a), opSchmidt U j * opSchmidt V j) /
        ((Fintype.card a : ℝ) * Fintype.card b)) ≤ opNorm (U - V) ^ 2 := by sorry

end HarrowNielsenRobust
