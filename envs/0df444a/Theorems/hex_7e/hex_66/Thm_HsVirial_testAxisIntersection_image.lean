-- Prove2me | Theorems.hex_7e.hex_66.Thm_HsVirial_testAxisIntersection_image
-- name    : HsVirial.testAxisIntersection_image
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:29:46.961504+00:00
-- url     : https://prove2.me/theorems/7e661893-a182-50c4-8eef-86d40a726003
-- title:
--   Hs Virial: test Axis Intersection image
-- statement:
--   The Hs Virial construction uses the test Axis Intersection image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L327-L379
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L327-L379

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

theorem HsVirial.testAxisIntersection_image (s : ℝ) (_hs : 0 ≤ s) :
    testSplit3 '' (ball (0 : HS3) 1 ∩ ball (testAxis3 s 0) 1) =
      testAxisIntersection s := by sorry
