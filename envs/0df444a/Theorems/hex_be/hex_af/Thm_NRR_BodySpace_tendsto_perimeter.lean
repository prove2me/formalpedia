-- Prove2me | Theorems.hex_be.hex_af.Thm_NRR_BodySpace_tendsto_perimeter
-- name    : NRR.BodySpace.tendsto_perimeter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:47:00.508714+00:00
-- url     : https://prove2.me/theorems/beaf2e91-69d3-5b6c-bfa6-d3be97987e27
-- title:
--   Body Space: tendsto perimeter
-- statement:
--   **Filter form of perimeter continuity.** Along any Hausdorff-convergent family in
--   `BodySpace K A` (with `A > 0`), the perimeters of the solid bridges converge to the perimeter of
--   the limit body.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/PerimeterContinuity.lean#L45-L54
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/PerimeterContinuity.lean#L45-L54

import Mathlib
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
import Definitions.hex_e6.hex_2c.Def_NRR_AreaPerimeter
import Definitions.hex_ee.hex_83.Def_NRR_BodySpace_PerimeterContinuity
set_option autoImplicit true
open Filter Topology
open NRR.Geometry
open NRR
open NRR.BodySpace
variable {K : Geometry.ConvexBody Plane} {A : ℝ}

theorem NRR.BodySpace.tendsto_perimeter
    (hA : 0 < A)
    {α : Type*} {l : Filter α}
    {C : α → BodySpace K A} {C₀ : BodySpace K A}
    (hC : Tendsto C l (𝓝 C₀)) :
    Tendsto
      (fun a => ((C a).toGeometryConvexBody hA).perimeter)
      l
      (𝓝 ((C₀.toGeometryConvexBody hA).perimeter)) := by sorry
