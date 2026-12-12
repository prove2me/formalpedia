-- Prove2me | Theorems.hex_6f.hex_38.Thm_CoolingCodesOptimalBounds_T02_right_branch_monotone
-- name    : CoolingCodesOptimalBounds.T02_right_branch_monotone
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:41:16.843588+00:00
-- url     : https://prove2.me/theorems/6f3802e6-3a6b-5324-b0ff-63404b6bd781
-- title:
--   T02 right branch monotone: T02: Right-Branch Monotonicity of intervalDist for ALL q >= p + 1 (Theorem 1 Core!):
-- statement:
--   T02: Right-Branch Monotonicity of intervalDist for ALL q >= p + 1 (Theorem 1 Core!):
--       For every q >= p + 1, (p + 1)*(w - 2) <= q*(w - 2), so (p + 1)*(w - 2) - x <= intervalDist w q x!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CoolingCodesOptimalBounds.T02_right_branch_monotone` from `src/lean/CoolingCodesCert.lean` (`ARR-2026-3Z52WEEHN48QF96M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal O(1) Closed-Form Hypergraph Bounds, Dual Gap-Closing BIBD/RBIBD Families, and Even-t Residual-Degree Refinement for (n, t, w, w-2)-Cooling Codes", AIRR.SCIENCE record ARR-2026-3Z52WEEHN48QF96M, https://airr.science/papers/ARR-2026-3Z52WEEHN48QF96M/ (DOI: 10.5281/zenodo.24641982) — src/lean/CoolingCodesCert.lean#L43-L55

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem CoolingCodesOptimalBounds.T02_right_branch_monotone (w q x : Nat) (hq : x / (w - 1) + 1 ≤ q) :
    (x / (w - 1) + 1) * (w - 2) - x ≤ intervalDist w q x := by sorry
