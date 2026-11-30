-- Prove2me | Theorems.hex_56.hex_be.Thm_NRR_PowerDiagram_continuous_bodyCellArea_weights
-- name    : NRR.PowerDiagram.continuous_bodyCellArea_weights
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:46:53.615705+00:00
-- url     : https://prove2.me/theorems/56be686e-c07d-5a09-bd3c-285eadd17efb
-- title:
--   Power Diagram: continuous body Cell Area weights
-- statement:
--   **Fixed‑site weight‑continuity of the restricted power‑cell area.** With sites `s` fixed and
--   pairwise distinct from `s i` (`hs`), the restricted cell area `w ↦ bodyCellArea K s w i` is
--   continuous. The hypothesis `hs` is necessary (see the module docstring).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellAreaContinuityWeights.lean#L84-L107
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellAreaContinuityWeights.lean#L84-L107

import Mathlib
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_d0.hex_58.Def_NRR_PowerDiagram_CellAlgebra
import Definitions.hex_34.hex_c7.Def_NRR_Geometry_HalfspaceFiniteIntersectionAreaContinuity
import Definitions.hex_72.hex_d0.Def_NRR_PowerDiagram_CellAreaContinuityWeights
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody MeasureTheory
open scoped RealInnerProductSpace
open NRR NRR.PowerDiagram
variable {n : ℕ}

theorem NRR.PowerDiagram.continuous_bodyCellArea_weights
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (i : Fin n)
    (hs : ∀ j, j ≠ i → s j ≠ s i) :
    Continuous fun w : Fin n → ℝ => bodyCellArea K s w i := by sorry
