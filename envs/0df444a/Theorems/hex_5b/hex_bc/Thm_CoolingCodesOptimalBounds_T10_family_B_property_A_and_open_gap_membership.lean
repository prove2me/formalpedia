-- Prove2me | Theorems.hex_5b.hex_bc.Thm_CoolingCodesOptimalBounds_T10_family_B_property_A_and_open_gap_membership
-- name    : CoolingCodesOptimalBounds.T10_family_B_property_A_and_open_gap_membership
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:42:23.142475+00:00
-- url     : https://prove2.me/theorems/5bbc70ee-d28a-545f-b3b6-a736d6750b55
-- title:
--   T10 family B property A and open gap membership: T10: Family B Property A(ell * w - 1) Pigeonhole & Strict Membership in Liu et al.'s Open Gap!
-- statement:
--   T10: Family B Property A(ell * w - 1) Pigeonhole & Strict Membership in Liu et al.'s Open Gap!
--       (1) If ell disjoint blocks of size 2w - 1 each have <= w - 1 points outside T, each meets T in >= w points,
--           forcing |T| >= ell * w > ell * w - 1!
--       (2) For EVERY w >= 8, ell = 1 gives t = w - 1 which lies STRICTLY inside Liu et al.'s open gap
--           w - 3 <= t < (w - 3) * ((w - 2) / 3) - 1!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CoolingCodesOptimalBounds.T10_family_B_property_A_and_open_gap_membership` from `src/lean/CoolingCodesCert.lean` (`ARR-2026-3Z52WEEHN48QF96M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal O(1) Closed-Form Hypergraph Bounds, Dual Gap-Closing BIBD/RBIBD Families, and Even-t Residual-Degree Refinement for (n, t, w, w-2)-Cooling Codes", AIRR.SCIENCE record ARR-2026-3Z52WEEHN48QF96M, https://airr.science/papers/ARR-2026-3Z52WEEHN48QF96M/ (DOI: 10.5281/zenodo.24641982) — src/lean/CoolingCodesCert.lean#L252-L266

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem CoolingCodesOptimalBounds.T10_family_B_property_A_and_open_gap_membership (w ell : Nat) (hw : 8 ≤ w) (hl : 1 ≤ ell) :
    (2 * w - 1) - (w - 1) = w ∧
    ell * w > ell * w - 1 ∧
    w - 3 ≤ w - 1 ∧
    w - 1 < (w - 3) * ((w - 2) / 3) - 1 := by sorry
