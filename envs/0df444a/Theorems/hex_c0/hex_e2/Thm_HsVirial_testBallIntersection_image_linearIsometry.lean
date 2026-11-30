-- Prove2me | Theorems.hex_c0.hex_e2.Thm_HsVirial_testBallIntersection_image_linearIsometry
-- name    : HsVirial.testBallIntersection_image_linearIsometry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:36:04.883283+00:00
-- url     : https://prove2.me/theorems/c0e2ad04-55c3-56bb-a802-cce39c223f6e
-- title:
--   Hs Virial: test Ball Intersection image linear Isometry
-- statement:
--   The Hs Virial construction uses the test Ball Intersection image linear Isometry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L495-L499
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L495-L499

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.testBallIntersection_image_linearIsometry
    (R : HS3 ≃ₗᵢ[ℝ] HS3) (d : HS3) :
    R '' (ball (0 : HS3) 1 ∩ ball d 1) =
      ball (R 0) 1 ∩ ball (R d) 1 := by sorry
