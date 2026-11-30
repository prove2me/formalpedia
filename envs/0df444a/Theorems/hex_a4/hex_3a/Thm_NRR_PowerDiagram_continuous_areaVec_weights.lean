-- Prove2me | Theorems.hex_a4.hex_3a.Thm_NRR_PowerDiagram_continuous_areaVec_weights
-- name    : NRR.PowerDiagram.continuous_areaVec_weights
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:56:19.535892+00:00
-- url     : https://prove2.me/theorems/a43ad1c8-2d16-5c17-b6e0-9a284ecd3429
-- title:
--   Power Diagram: continuous area Vec weights
-- statement:
--   **Fixed‑site weight‑continuity of the area vector.** With sites `s` fixed and pairwise
--   distinct (`hs`), the vector‑valued area map `w ↦ areaVec K s w` is continuous in the weights.
--   The injectivity hypothesis is necessary (see the module docstring).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellAreaVector.lean#L62-L66
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellAreaVector.lean#L62-L66

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_6c.hex_f1.Def_NRR_PowerDiagram_BodyCellPartition
import Definitions.hex_72.hex_d0.Def_NRR_PowerDiagram_CellAreaContinuityWeights
import Definitions.hex_ca.hex_14.Def_NRR_PowerDiagram_CellAreaVector
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody MeasureTheory
open NRR NRR.PowerDiagram
variable {n : ℕ}

theorem NRR.PowerDiagram.continuous_areaVec_weights
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (hs : Function.Injective s) :
    Continuous fun w : Fin n → ℝ => areaVec K s w := by sorry
