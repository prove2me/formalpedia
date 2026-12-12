-- Prove2me | Theorems.hex_b8.hex_dc.Thm_CoolingCodesOptimalBounds_T07_family_A_edge_budget_identity
-- name    : CoolingCodesOptimalBounds.T07_family_A_edge_budget_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:42:02.075187+00:00
-- url     : https://prove2.me/theorems/b8dc57e4-2086-5e28-8aff-03ba98e9cafc
-- title:
--   T07 family A edge budget identity: T07: Family A Exact Edge-Budget Identity:
-- statement:
--   T07: Family A Exact Edge-Budget Identity:
--       2 * ell * C(2w - 4, 2) = 2 * ((2w - 3) * ell * (w - 3) + ell), i.e.
--       ell * (2w - 4) * (2w - 5) = 2 * ((2w - 3) * (ell * (w - 3)) + ell)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CoolingCodesOptimalBounds.T07_family_A_edge_budget_identity` from `src/lean/CoolingCodesCert.lean` (`ARR-2026-3Z52WEEHN48QF96M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal O(1) Closed-Form Hypergraph Bounds, Dual Gap-Closing BIBD/RBIBD Families, and Even-t Residual-Degree Refinement for (n, t, w, w-2)-Cooling Codes", AIRR.SCIENCE record ARR-2026-3Z52WEEHN48QF96M, https://airr.science/papers/ARR-2026-3Z52WEEHN48QF96M/ (DOI: 10.5281/zenodo.24641982) — src/lean/CoolingCodesCert.lean#L173-L199

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem CoolingCodesOptimalBounds.T07_family_A_edge_budget_identity (w ell : Nat) (hw : 4 ≤ w) :
    ell * ((2 * w - 4) * (2 * w - 5)) = 2 * ((2 * w - 3) * (ell * (w - 3)) + ell) := by sorry
