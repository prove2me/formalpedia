-- Prove2me | Theorems.hex_ae.hex_8c.Thm_YM246_int_add_sq
-- name    : YM246.int_add_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:38:38.275774+00:00
-- url     : https://prove2.me/theorems/ae8cf3a9-c066-5630-8f01-82eba1aeb575
-- title:
--   Int add sq (ARR-2026-3CCKMJ43D99DATBP)
-- statement:
--   Formalized theorem `YM246.int_add_sq` from **Exact Adjoint-Curvature Rigidity, Physical-Space Reflection-Positivity Dichotomy, and Non-Perturbative Bulk Transition Brackets for 4D SU(N) Bhanot-Creutz Lattice Gauge Theory on D4 and Z4** (`ARR-2026-3CCKMJ43D99DATBP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-3CCKMJ43D99DATBP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Adjoint-Curvature Rigidity, Physical-Space Reflection-Positivity Dichotomy, and Non-Perturbative Bulk Transition Brackets for 4D SU(N) Bhanot-Creutz Latti", AIRR.SCIENCE record ARR-2026-3CCKMJ43D99DATBP, https://airr.science/papers/ARR-2026-3CCKMJ43D99DATBP/ — src/lean/Core.lean#L129-L131

import Definitions.hex_e6.hex_6a.Def_Core_9DATBP

open YM246

theorem YM246.int_add_sq (a b : Int) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by sorry
