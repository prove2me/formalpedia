-- Prove2me | Theorems.hex_55.hex_bc.Thm_NRR_Geometry_ConvexBody_subset_iInter_support_halfspace
-- name    : NRR.Geometry.ConvexBody.subset_iInter_support_halfspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:18:25.231103+00:00
-- url     : https://prove2.me/theorems/55bc37a7-5551-5b68-a122-f7f8b5cfc794
-- title:
--   Convex Body: subset i Inter support halfspace
-- statement:
--   **Half-space inclusion.** `K` is contained in the intersection of all its supporting
--   half-spaces. (The reverse inclusion, i.e. exact reconstruction, requires a separation theorem
--   and is not claimed here.)
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/SupportFunction.lean#L76-L81
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/SupportFunction.lean#L76-L81

import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
import Definitions.hex_24.hex_82.Def_NRR_Geometry_ConvexBody_SupportFunctionTransform
import Definitions.hex_eb.hex_b5.Def_NRR_Geometry_ConvexBody_Width
import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Definitions.hex_a2.hex_6f.Def_NRR_Geometry_ConvexBody_WidthIdentities
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Definitions.hex_b3.hex_49.Def_NRR_SupportFunction
set_option autoImplicit true
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody

theorem NRR.Geometry.ConvexBody.subset_iInter_support_halfspace (K : ConvexBody Plane) :
    (K : Set Plane) ⊆ ⋂ u : Plane, {x : Plane | ⟪x, u⟫ ≤ K.supportFn u} := by sorry
