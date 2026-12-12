-- Prove2me | Theorems.hex_83.hex_3b.Thm_NoncommutativeTraceGeometry_gt_2x2_step1_commutator_orthogonality_peak
-- name    : NoncommutativeTraceGeometry.gt_2x2_step1_commutator_orthogonality_peak
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:13:53.312383+00:00
-- url     : https://prove2.me/theorems/833b8a1e-a37c-5af1-b51c-c34d5e881002
-- title:
--   Gt 2x2 step1 commutator orthogonality peak: Theorem 4.1(b1): Exact 2x2 Step-1 commutator deficit peaks symmetrically at orthogonality u = 0
-- statement:
--   Theorem 4.1(b1): Exact 2x2 Step-1 commutator deficit peaks symmetrically at orthogonality u = 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NoncommutativeTraceGeometry.gt_2x2_step1_commutator_orthogonality_peak` from `src/lean/NoncommutativeTraceGeometry.lean` (`ARR-2026-5GEASVF4F98QS8D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Commutative Trace-Inequality, Araki-Lieb-Thirring, Golden-Thompson, and Operator-Mean Geometry", AIRR.SCIENCE record ARR-2026-5GEASVF4F98QS8D2, https://airr.science/papers/ARR-2026-5GEASVF4F98QS8D2/ — src/lean/NoncommutativeTraceGeometry.lean#L357-L375

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem NoncommutativeTraceGeometry.gt_2x2_step1_commutator_orthogonality_peak
    (E sa sb s u : Int) (hE : 0 ≤ E) (hu_lo : -s ≤ u) (hu_hi : u ≤ s) :
    let C_u := 4 * E * sa ^ 2 * sb ^ 2 * (s ^ 2 - u ^ 2)
    let C_0 := 4 * E * sa ^ 2 * sb ^ 2 * s ^ 2
    0 ≤ C_u ∧ C_u ≤ C_0 ∧ C_0 - C_u = 4 * E * sa ^ 2 * sb ^ 2 * u ^ 2 := by sorry
