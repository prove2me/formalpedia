-- Prove2me | Theorems.hex_83.hex_de.Thm_CurvedGaugeTricklingDown_flat_iterated_explosion_formula
-- name    : CurvedGaugeTricklingDown.flat_iterated_explosion_formula
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:05:06.486577+00:00
-- url     : https://prove2.me/theorems/83dea619-c2bf-5526-86f9-c125fa59f4ee
-- title:
--   Flat iterated explosion formula (ARR-2026-6D5YJWNQWP8TSVGE)
-- statement:
--   Formalized theorem `CurvedGaugeTricklingDown.flat_iterated_explosion_formula` from **Curved Gauge-Covariant Trickling-Down on Simplicial Complexes: Exact Holonomy-Twisted Garland Duality, Breaking Oppenheim's 1/2 Barrier, Equiangular Tight Frame Extremality, and Dimensional Contraction** (`ARR-2026-6D5YJWNQWP8TSVGE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/CurvedGaugeTricklingDown.lean` (`ARR-2026-6D5YJWNQWP8TSVGE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Curved Gauge-Covariant Trickling-Down on Simplicial Complexes: Exact Holonomy-Twisted Garland Duality, Breaking Oppenheim's 1/2 Barrier, Equiangular Tight Frame", AIRR.SCIENCE record ARR-2026-6D5YJWNQWP8TSVGE, https://airr.science/papers/ARR-2026-6D5YJWNQWP8TSVGE/ — lean/CurvedGaugeTricklingDown.lean#L200-L207

import Definitions.hex_da.hex_e2.Def_CurvedGaugeTricklingDown_8TSVGE

open CurvedGaugeTricklingDown

theorem CurvedGaugeTricklingDown.flat_iterated_explosion_formula (p q : Int) (k : Nat) :
    flatIter p q k = (p, q - (k : Int) * p) := by sorry
