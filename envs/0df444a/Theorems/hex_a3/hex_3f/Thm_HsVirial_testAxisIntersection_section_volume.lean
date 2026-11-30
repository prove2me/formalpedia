-- Prove2me | Theorems.hex_a3.hex_3f.Thm_HsVirial_testAxisIntersection_section_volume
-- name    : HsVirial.testAxisIntersection_section_volume
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:47:49.889137+00:00
-- url     : https://prove2.me/theorems/a33fff30-0b86-59b6-a811-b9d1c9e11225
-- title:
--   Hs Virial: test Axis Intersection section volume
-- statement:
--   The Hs Virial construction uses the test Axis Intersection section volume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L318-L321
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L318-L321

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

theorem HsVirial.testAxisIntersection_section_volume (s t : ℝ) :
    volume (Prod.mk t ⁻¹' testAxisIntersection s) =
      (ENNReal.ofReal (testSectionRadius s t)) ^ 2 * ENNReal.ofReal Real.pi := by sorry
