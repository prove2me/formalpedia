-- Prove2me | Theorems.hex_85.hex_88.Thm_CurvedGaugeTricklingDown_curved_strictly_breaks_half_barrier
-- name    : CurvedGaugeTricklingDown.curved_strictly_breaks_half_barrier
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:04:16.879873+00:00
-- url     : https://prove2.me/theorems/858826cb-430d-58fa-b81b-ac21b561d1b3
-- title:
--   Curved strictly breaks half barrier: Strict breaking of Oppenheim's `1/2` barrier: for every `k > 0`, `m > 0`, `r >= 0`
-- statement:
--   Strict breaking of Oppenheim's `1/2` barrier: for every `k > 0`, `m > 0`, `r >= 0`
--       with `r^2 = (D - 2*m)^2 + 4*m*k`, we have `D + r > 2*m`, i.e., `T_kappa(mu) < 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CurvedGaugeTricklingDown.curved_strictly_breaks_half_barrier` from `lean/CurvedGaugeTricklingDown.lean` (`ARR-2026-6D5YJWNQWP8TSVGE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Curved Gauge-Covariant Trickling-Down on Simplicial Complexes: Exact Holonomy-Twisted Garland Duality, Breaking Oppenheim's 1/2 Barrier, Equiangular Tight Frame", AIRR.SCIENCE record ARR-2026-6D5YJWNQWP8TSVGE, https://airr.science/papers/ARR-2026-6D5YJWNQWP8TSVGE/ — lean/CurvedGaugeTricklingDown.lean#L73-L94

import Definitions.hex_da.hex_e2.Def_CurvedGaugeTricklingDown_8TSVGE

open CurvedGaugeTricklingDown

theorem CurvedGaugeTricklingDown.curved_strictly_breaks_half_barrier (D k m r : Int)
    (hk : k > 0) (hm_pos : m > 0) (hr_nonneg : r ≥ 0)
    (hr : r * r = (D - 2 * m) * (D - 2 * m) + 4 * m * k) :
    D + r > 2 * m := by sorry
