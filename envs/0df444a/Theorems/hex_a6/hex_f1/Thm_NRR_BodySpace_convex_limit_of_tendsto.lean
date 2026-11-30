-- Prove2me | Theorems.hex_a6.hex_f1.Thm_NRR_BodySpace_convex_limit_of_tendsto
-- name    : NRR.BodySpace.convex_limit_of_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:27:50.035575+00:00
-- url     : https://prove2.me/theorems/a6f18996-bb52-464a-84d9-8e33f18619a1
-- title:
--   Body Space: convex limit of tendsto
-- statement:
--   The Hausdorff limit of convex nonempty compact sets is convex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/ConvexClosed.lean#L120-L130
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/ConvexClosed.lean#L120-L130

import Mathlib
import Definitions.hex_cb.hex_79.Def_NRR_BodySpace_Topology
import Definitions.hex_40.hex_81.Def_NRR_BodySpace_ConvexClosed
set_option autoImplicit true
open MeasureTheory Metric Filter Topology EMetric
open NRR.Geometry
open NRR
open NRR.BodySpace
variable {C : ℕ → TopologicalSpace.NonemptyCompacts Plane}
variable {C₀ : TopologicalSpace.NonemptyCompacts Plane}

theorem NRR.BodySpace.convex_limit_of_tendsto
    (hC : Tendsto C atTop (𝓝 C₀))
    (hconv : ∀ m, Convex ℝ (C m : Set Plane)) :
    Convex ℝ (C₀ : Set Plane) := by sorry
