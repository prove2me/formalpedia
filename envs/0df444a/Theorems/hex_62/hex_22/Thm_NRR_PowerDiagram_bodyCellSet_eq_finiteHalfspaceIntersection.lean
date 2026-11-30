-- Prove2me | Theorems.hex_62.hex_22.Thm_NRR_PowerDiagram_bodyCellSet_eq_finiteHalfspaceIntersection
-- name    : NRR.PowerDiagram.bodyCellSet_eq_finiteHalfspaceIntersection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:32:57.375929+00:00
-- url     : https://prove2.me/theorems/62225d7a-87da-5078-8c64-88c657394dc4
-- title:
--   Power Diagram: body Cell Set eq finite Halfspace Intersection
-- statement:
--   **Restricted power cell as a fixed‑normal finite halfspace intersection.** With sites `s`
--   fixed, `bodyCellSet K s w i` is exactly the finite intersection of `K` with the fixed‑normal
--   halfspaces `sepNormal s i j` at the (weight‑dependent) offsets `sepOffset s w i j`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellAreaContinuityWeights.lean#L48-L54
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellAreaContinuityWeights.lean#L48-L54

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

theorem NRR.PowerDiagram.bodyCellSet_eq_finiteHalfspaceIntersection
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ) (i : Fin n) :
    bodyCellSet K s w i =
      finiteHalfspaceIntersection K (fun j => sepNormal s i j)
        (fun j => sepOffset s w i j) := by sorry
