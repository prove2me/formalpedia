-- Prove2me | Theorems.hex_b4.hex_c7.Thm_HsVirial_testSectionRadius_sq_eq_zero_of_gt
-- name    : HsVirial.testSectionRadius_sq_eq_zero_of_gt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:39.216995+00:00
-- url     : https://prove2.me/theorems/b4c7df8f-3412-5f31-aaca-95e3f0a81c50
-- title:
--   Hs Virial: test Section Radius sq eq zero of gt
-- statement:
--   The Hs Virial construction uses the test Section Radius sq eq zero of gt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L179-L186
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L179-L186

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

theorem HsVirial.testSectionRadius_sq_eq_zero_of_gt (s t : ℝ) (h : 1 < t) :
    testSectionRadius s t ^ 2 = 0 := by sorry
