-- Prove2me | Theorems.hex_95.hex_30.Thm_CoolingCodesOptimalBounds_T16_property_C_symmetric_difference
-- name    : CoolingCodesOptimalBounds.T16_property_C_symmetric_difference
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:43:05.009277+00:00
-- url     : https://prove2.me/theorems/95306b99-53d2-5959-878e-4532b4173f32
-- title:
--   T16 property C symmetric difference: T16: Universal Property C(w - 2) Intersection-to-Symmetric-Difference Lemma:
-- statement:
--   T16: Universal Property C(w - 2) Intersection-to-Symmetric-Difference Lemma:
--       If two w-subsets A, B intersect in at most 1 element (|A ∩ B| <= 1), then
--       |A Δ B| = 2*w - 2*|A ∩ B| >= 2*w - 2 >= 2*(w - 2) + 1!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CoolingCodesOptimalBounds.T16_property_C_symmetric_difference` from `src/lean/CoolingCodesCert.lean` (`ARR-2026-3Z52WEEHN48QF96M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal O(1) Closed-Form Hypergraph Bounds, Dual Gap-Closing BIBD/RBIBD Families, and Even-t Residual-Degree Refinement for (n, t, w, w-2)-Cooling Codes", AIRR.SCIENCE record ARR-2026-3Z52WEEHN48QF96M, https://airr.science/papers/ARR-2026-3Z52WEEHN48QF96M/ (DOI: 10.5281/zenodo.24641982) — src/lean/CoolingCodesCert.lean#L334-L339

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem CoolingCodesOptimalBounds.T16_property_C_symmetric_difference (w inter : Nat) (hw : 2 ≤ w) (hi : inter ≤ 1) :
    2 * (w - 2) + 1 ≤ 2 * w - 2 * inter := by sorry
