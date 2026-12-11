-- Prove2me | Theorems.hex_7b.hex_35.Thm_YM246_iPairs_props
-- name    : YM246.iPairs_props
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:38:58.573054+00:00
-- url     : https://prove2.me/theorems/7b35db06-dc9f-59c9-94c4-107b6217e8cc
-- title:
--   I Pairs props (ARR-2026-3CCKMJ43D99DATBP)
-- statement:
--   Formalized theorem `YM246.iPairs_props` from **Exact Adjoint-Curvature Rigidity, Physical-Space Reflection-Positivity Dichotomy, and Non-Perturbative Bulk Transition Brackets for 4D SU(N) Bhanot-Creutz Lattice Gauge Theory on D4 and Z4** (`ARR-2026-3CCKMJ43D99DATBP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-3CCKMJ43D99DATBP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Adjoint-Curvature Rigidity, Physical-Space Reflection-Positivity Dichotomy, and Non-Perturbative Bulk Transition Brackets for 4D SU(N) Bhanot-Creutz Latti", AIRR.SCIENCE record ARR-2026-3CCKMJ43D99DATBP, https://airr.science/papers/ARR-2026-3CCKMJ43D99DATBP/ — src/lean/Core.lean#L390-L405

import Definitions.hex_e6.hex_6a.Def_Core_9DATBP

open YM246

theorem YM246.iPairs_props (k : Nat) :
    (iPairs k).length = 2 * k ∧
    sumRe2 (iPairs k) = 0 ∧
    sumIm2One (iPairs k) = 0 ∧
    sumIm2Sqrt3 (iPairs k) = 0 ∧
    sumAngle6 (iPairs k) % 12 = 0 := by sorry
