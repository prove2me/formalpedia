-- Prove2me | Theorems.hex_d2.hex_33.Thm_CoolingCodesOptimalBounds_T01_left_branch_monotone
-- name    : CoolingCodesOptimalBounds.T01_left_branch_monotone
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:41:06.522384+00:00
-- url     : https://prove2.me/theorems/d2333965-c6d2-589c-91a7-85f1b85369ff
-- title:
--   T01 left branch monotone: T01: Left-Branch Monotonicity of intervalDist for ALL q <= p = x / (w - 1) (Theorem 1 Core!):
-- statement:
--   T01: Left-Branch Monotonicity of intervalDist for ALL q <= p = x / (w - 1) (Theorem 1 Core!):
--       For every q <= p, q*(w-1) <= p*(w-1) <= x, so intervalDist w p x <= intervalDist w q x!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CoolingCodesOptimalBounds.T01_left_branch_monotone` from `src/lean/CoolingCodesCert.lean` (`ARR-2026-3Z52WEEHN48QF96M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal O(1) Closed-Form Hypergraph Bounds, Dual Gap-Closing BIBD/RBIBD Families, and Even-t Residual-Degree Refinement for (n, t, w, w-2)-Cooling Codes", AIRR.SCIENCE record ARR-2026-3Z52WEEHN48QF96M, https://airr.science/papers/ARR-2026-3Z52WEEHN48QF96M/ (DOI: 10.5281/zenodo.24641982) — src/lean/CoolingCodesCert.lean#L21-L41

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem CoolingCodesOptimalBounds.T01_left_branch_monotone (w q x : Nat) (hw : 4 ≤ w) (hq : q ≤ x / (w - 1)) :
    x - (x / (w - 1)) * (w - 1) ≤ intervalDist w q x := by sorry
