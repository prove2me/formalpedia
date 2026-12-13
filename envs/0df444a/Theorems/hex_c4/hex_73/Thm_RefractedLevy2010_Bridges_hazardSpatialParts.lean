-- Prove2me | Theorems.hex_c4.hex_73.Thm_RefractedLevy2010_Bridges_hazardSpatialParts
-- name    : RefractedLevy2010.Bridges.hazardSpatialParts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:08:08.518637+00:00
-- url     : https://prove2.me/theorems/c473b90f-4658-5776-87cb-57d703f83758
-- title:
--   Read the spatial hazard operator by integration by parts
-- statement:
--   Read the spatial hazard operator by integration by parts.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.hazardSpatialParts (V H : ℝ → ℝ) (b x : ℝ) (hbx : b≤x)
    (hAC : AbsolutelyContinuousOnInterval H b x)
    (hV : AbsolutelyContinuousOnInterval V 0 (x-b)) :
    (∫ z in b..x,V (x-z)*deriv H z) =
      V 0*H x-V (x-b)*H b+(∫ z in b..x,deriv V (x-z)*H z)  := by sorry
