-- Prove2me | Theorems.hex_6b.hex_20.Thm_CoolingCodesOptimalBounds_T11_even_t_B_is_perfect_square
-- name    : CoolingCodesOptimalBounds.T11_even_t_B_is_perfect_square
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:42:31.85534+00:00
-- url     : https://prove2.me/theorems/6b203e6d-1212-5fe8-a93f-7e368576a063
-- title:
--   T11 even t B is perfect square: T11: Exact Perfect-Square Identity for Even t = 2r (Theorem 3 Core!):
-- statement:
--   T11: Exact Perfect-Square Identity for Even t = 2r (Theorem 3 Core!):
--       B(w, 2r) = C(w + r - 1, 2) + C(w + r, 2) = (w + r - 1)^2, i.e., in doubled integers:
--       (w + r - 1)*(w + r - 2) + (w + r)*(w + r - 1) = 2 * (w + r - 1) * (w + r - 1)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CoolingCodesOptimalBounds.T11_even_t_B_is_perfect_square` from `src/lean/CoolingCodesCert.lean` (`ARR-2026-3Z52WEEHN48QF96M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal O(1) Closed-Form Hypergraph Bounds, Dual Gap-Closing BIBD/RBIBD Families, and Even-t Residual-Degree Refinement for (n, t, w, w-2)-Cooling Codes", AIRR.SCIENCE record ARR-2026-3Z52WEEHN48QF96M, https://airr.science/papers/ARR-2026-3Z52WEEHN48QF96M/ (DOI: 10.5281/zenodo.24641982) — src/lean/CoolingCodesCert.lean#L268-L278

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem CoolingCodesOptimalBounds.T11_even_t_B_is_perfect_square (w r : Nat) (h : 2 ≤ w + r) :
    (w + r - 1) * (w + r - 2) + (w + r) * (w + r - 1) = 2 * ((w + r - 1) * (w + r - 1)) := by sorry
