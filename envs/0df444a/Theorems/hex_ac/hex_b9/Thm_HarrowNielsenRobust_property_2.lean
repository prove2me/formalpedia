-- Prove2me | Theorems.hex_ac.hex_b9.Thm_HarrowNielsenRobust_property_2
-- name    : HarrowNielsenRobust.property_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:30.19255+00:00
-- url     : https://prove2.me/theorems/acb98e4f-ea07-55b5-9e76-2e4c28263451
-- title:
--   Property 2 (Local unitary invariance, p. 10) — $R_r((U_A\otimes U_B)\circ\mathcal E\circ(V_A\otimes V_B))=R_r(\mathcal E)$
-- statement:
--   For every trace-preserving quantum operation $\mathcal E$ on $A\otimes B$ and local unitaries $U_A,V_A$ on $A$ and $U_B,V_B$ on $B$, $R_r((U_A\otimes U_B)\circ\mathcal E\circ(V_A\otimes V_B))=R_r(\mathcal E)$ (Eq. (56)).
--
--   Differences from the source:
--   - reading: "any quantum operation E" in Sec. V → E completely positive and trace-preserving (IsChannel E); reason: Sec. V standing convention "Suppose E and F are trace-preserving quantum operations" (p. 9); R_r(E) = R(E‖D) is defined there for such E
--   - encoding: systems A, B of dimensions d_A, d_B ≥ 1 (p. 2) → finite nonempty index types a, b with d_A = card a, d_B = card b; reason: every finite-dimensional system is ℂ^n for a finite basis; nonemptiness is the standing assumption d ≥ 1 (excludes only the degenerate zero-dimensional case)
--   - encoding: robustness = smallest t ≥ 0 (min), +∞ if none (pp. 7, 9) → infimum in ℝ≥0∞ over t : ℝ≥0, ⊤ for the empty set; reason: the separable cone is closed, so the infimum is attained whenever finite; same values
-- source:
--   arXiv:quant-ph/0301108v1, Property 2 (Local unitary invariance, p. 10), p. 10

import Mathlib
import Definitions.hex_3a.hex_2e.Def_HarrowNielsenRobust_Robustness

set_option autoImplicit false

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

/-- Property 2 (local unitary invariance), Eq. (56), arXiv:quant-ph/0301108v1, p. 10. For local
unitaries `U_A`, `V_A` on `A` and `U_B`, `V_B` on `B`,
`R_r((U_A ⊗ U_B) ∘ E ∘ (V_A ⊗ V_B)) = R_r(E)`. -/
theorem property_2 {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] (E : MatrixMap (a × b) (a × b) ℂ) (hE : IsChannel E)
    (UA VA : Matrix a a ℂ) (UB VB : Matrix b b ℂ)
    (hUA : UA ∈ Matrix.unitaryGroup a ℂ) (hVA : VA ∈ Matrix.unitaryGroup a ℂ)
    (hUB : UB ∈ Matrix.unitaryGroup b ℂ) (hVB : VB ∈ Matrix.unitaryGroup b ℂ) :
    randomRob (adU (UA ⊗ₖ UB) ∘ₗ E ∘ₗ adU (VA ⊗ₖ VB)) = randomRob E := by sorry

end HarrowNielsenRobust
