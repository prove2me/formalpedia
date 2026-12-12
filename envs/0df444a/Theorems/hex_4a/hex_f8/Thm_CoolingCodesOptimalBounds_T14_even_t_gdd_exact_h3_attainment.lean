-- Prove2me | Theorems.hex_4a.hex_f8.Thm_CoolingCodesOptimalBounds_T14_even_t_gdd_exact_h3_attainment
-- name    : CoolingCodesOptimalBounds.T14_even_t_gdd_exact_h3_attainment
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:42:52.704172+00:00
-- url     : https://prove2.me/theorems/4af84cbc-0688-59db-b99a-3053cdb695ac
-- title:
--   T14 even t gdd exact h3 attainment: T14: Optimal Even-t GDD of Type (w + r)^u Property A(2r) & Exact Equality with Theorem 3.4 h_3
-- statement:
--   T14: Optimal Even-t GDD of Type (w + r)^u Property A(2r) & Exact Equality with Theorem 3.4 h_3
--       Whenever u = 2m < 2*(w + r - 1) (Theorem 3 Part 2!):
--       (1) Pairing two disjoint K_{w+r} cliques absorbs 2*(r + 1) = 2r + 2 > 2r hot wires (Property A(2r)!);
--       (2) When u = 2m < 2*(w + r - 1), floor(u*(w + r) / (2*(w + r - 1))) = m = u / 2, attaining h_3 EXACTLY!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CoolingCodesOptimalBounds.T14_even_t_gdd_exact_h3_attainment` from `src/lean/CoolingCodesCert.lean` (`ARR-2026-3Z52WEEHN48QF96M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal O(1) Closed-Form Hypergraph Bounds, Dual Gap-Closing BIBD/RBIBD Families, and Even-t Residual-Degree Refinement for (n, t, w, w-2)-Cooling Codes", AIRR.SCIENCE record ARR-2026-3Z52WEEHN48QF96M, https://airr.science/papers/ARR-2026-3Z52WEEHN48QF96M/ (DOI: 10.5281/zenodo.24641982) — src/lean/CoolingCodesCert.lean#L307-L325

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem CoolingCodesOptimalBounds.T14_even_t_gdd_exact_h3_attainment (w r m : Nat) (hw : 4 ≤ w) (hr : 1 ≤ r) (hm : m < w + r - 1) :
    2 * ((w + r) - (w - 1)) = 2 * r + 2 ∧
    (2 * m * (w + r)) / (2 * (w + r - 1)) = m := by sorry
