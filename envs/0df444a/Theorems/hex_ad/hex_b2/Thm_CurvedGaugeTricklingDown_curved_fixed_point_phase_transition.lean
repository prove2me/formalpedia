-- Prove2me | Theorems.hex_ad.hex_b2.Thm_CurvedGaugeTricklingDown_curved_fixed_point_phase_transition
-- name    : CurvedGaugeTricklingDown.curved_fixed_point_phase_transition
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:04:54.436152+00:00
-- url     : https://prove2.me/theorems/adb2b0f4-2873-5a55-8036-03e844bc8c56
-- title:
--   Curved fixed point phase transition: Exact fixed-point evaluation of the curved quadratic at `lam = mu`:
-- statement:
--   Exact fixed-point evaluation of the curved quadratic at `lam = mu`:
--       `(kappa + mu - 1)*mu^2 + mu - mu = mu^2 * (kappa + mu - 1)` (cleared by `D`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CurvedGaugeTricklingDown.curved_fixed_point_phase_transition` from `lean/CurvedGaugeTricklingDown.lean` (`ARR-2026-6D5YJWNQWP8TSVGE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Curved Gauge-Covariant Trickling-Down on Simplicial Complexes: Exact Holonomy-Twisted Garland Duality, Breaking Oppenheim's 1/2 Barrier, Equiangular Tight Frame", AIRR.SCIENCE record ARR-2026-6D5YJWNQWP8TSVGE, https://airr.science/papers/ARR-2026-6D5YJWNQWP8TSVGE/ — lean/CurvedGaugeTricklingDown.lean#L156-L160

import Definitions.hex_da.hex_e2.Def_CurvedGaugeTricklingDown_8TSVGE

open CurvedGaugeTricklingDown

theorem CurvedGaugeTricklingDown.curved_fixed_point_phase_transition (D k m : Int) :
    (k + m - D) * m * m + D * D * m - D * D * m = m * m * (k + m - D) := by sorry
