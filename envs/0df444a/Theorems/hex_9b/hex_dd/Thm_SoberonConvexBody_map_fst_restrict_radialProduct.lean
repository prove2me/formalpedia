-- Prove2me | Theorems.hex_9b.hex_dd.Thm_SoberonConvexBody_map_fst_restrict_radialProduct
-- name    : SoberonConvexBody.map_fst_restrict_radialProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:42:50.489145+00:00
-- url     : https://prove2.me/theorems/9bddd6b8-354d-51b3-859b-6c1d9a3a5200
-- title:
--   Soberon Convex Body: map fst restrict radial Product
-- statement:
--   Projecting a four-dimensional radial region in polar coordinates onto its
--   angular variable produces the expected density `a(u) / 4` on the sphere.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L466-L501
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L466-L501

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators

theorem SoberonConvexBody.map_fst_restrict_radialProduct
    (a : Metric.sphere (0 : E4) 1 → ℝ)
    (ha : Measurable a) (hpos : ∀ u, 0 ≤ a u) :
    Measure.map Prod.fst
        ((volume.toSphere.prod (Measure.volumeIoiPow 3)).restrict
          {p : Metric.sphere (0 : E4) 1 × Set.Ioi (0 : ℝ) |
            (p.2 : ℝ) ^ 4 ≤ a p.1}) =
      volume.toSphere.withDensity
        (fun u => (Real.toNNReal (a u / 4) : ENNReal)) := by sorry
