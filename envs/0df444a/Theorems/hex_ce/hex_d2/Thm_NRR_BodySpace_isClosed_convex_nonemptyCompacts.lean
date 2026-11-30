-- Prove2me | Theorems.hex_ce.hex_d2.Thm_NRR_BodySpace_isClosed_convex_nonemptyCompacts
-- name    : NRR.BodySpace.isClosed_convex_nonemptyCompacts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:27:01.997456+00:00
-- url     : https://prove2.me/theorems/ced22f72-bd7e-5452-91d6-8d22023c4979
-- title:
--   Body Space: is Closed convex nonempty Compacts
-- statement:
--   **Convexity is closed in the Hausdorff hyperspace.** The set of convex nonempty compact planar
--   sets is closed in `TopologicalSpace.NonemptyCompacts Plane`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/ConvexClosed.lean#L134-L141
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/ConvexClosed.lean#L134-L141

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

theorem NRR.BodySpace.isClosed_convex_nonemptyCompacts :
    IsClosed {
      C : TopologicalSpace.NonemptyCompacts Plane |
        Convex ℝ (C : Set Plane)
    } := by sorry
