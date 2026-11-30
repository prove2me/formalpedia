-- Prove2me | Theorems.hex_56.hex_80.Thm_HsVirial_testAxisIntersection_section
-- name    : HsVirial.testAxisIntersection_section
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:29:46.796133+00:00
-- url     : https://prove2.me/theorems/568015c7-8697-5dbf-9682-fd1a1630b2f7
-- title:
--   Hs Virial: test Axis Intersection section
-- statement:
--   The Hs Virial construction uses the test Axis Intersection section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L298-L316
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L298-L316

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

theorem HsVirial.testAxisIntersection_section (s t : ℝ) :
    Prod.mk t ⁻¹' testAxisIntersection s =
      ball (0 : HS2) (testSectionRadius s t) := by sorry
