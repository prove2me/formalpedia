-- Prove2me | Theorems.hex_6c.hex_21.Thm_HsVirial_testAxisIntersection_volume_real_as_integral
-- name    : HsVirial.testAxisIntersection_volume_real_as_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:56.914204+00:00
-- url     : https://prove2.me/theorems/6c21ead8-9c47-534f-a4f9-270ebf4e20bb
-- title:
--   Hs Virial: test Axis Intersection volume real as integral
-- statement:
--   The Hs Virial construction uses the test Axis Intersection volume real as integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L409-L469
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L409-L469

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

theorem HsVirial.testAxisIntersection_volume_real_as_integral (s : ℝ) (hs : 0 ≤ s) :
    (volume : Measure HS3).real
        (ball (0 : HS3) 1 ∩ ball (testAxis3 s 0) 1) =
      ∫ t : ℝ, (volume : Measure HS2).real
        (Prod.mk t ⁻¹' testAxisIntersection s) := by sorry
