-- Prove2me | Theorems.hex_85.hex_7d.Thm_NRR_PowerDiagram_bodyCellSet_eq_finiteHalfspaceIntersection_offDiag
-- name    : NRR.PowerDiagram.bodyCellSet_eq_finiteHalfspaceIntersection_offDiag
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:52:00.636447+00:00
-- url     : https://prove2.me/theorems/857dcc1a-0df3-54ec-888b-292f89244f9d
-- title:
--   Power Diagram: body Cell Set eq finite Halfspace Intersection off Diag
-- statement:
--   The Power Diagram construction uses the body Cell Set eq finite Halfspace Intersection off Diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellAreaContinuityWeights.lean#L71-L79
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellAreaContinuityWeights.lean#L71-L79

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

theorem NRR.PowerDiagram.bodyCellSet_eq_finiteHalfspaceIntersection_offDiag
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ) (i : Fin n) :
    bodyCellSet K s w i =
      finiteHalfspaceIntersection K
        (fun j : {j : Fin n // j ≠ i} => sepNormal s i j.1)
        (fun j : {j : Fin n // j ≠ i} => sepOffset s w i j.1) := by sorry
