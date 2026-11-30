-- Prove2me | Theorems.hex_da.hex_d1.Thm_HsVirial_testSectionRadius_sq_eq_left
-- name    : HsVirial.testSectionRadius_sq_eq_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:35.282699+00:00
-- url     : https://prove2.me/theorems/dad1e3c5-424f-5017-b84b-e7e6fadce782
-- title:
--   Hs Virial: test Section Radius sq eq left
-- statement:
--   The Hs Virial construction uses the test Section Radius sq eq left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L148-L168
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L148-L168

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

theorem HsVirial.testSectionRadius_sq_eq_left (s t : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hmid : s / 2 < t) (htop : t ≤ 1) :
    testSectionRadius s t ^ 2 = 1 - t ^ 2 := by sorry
