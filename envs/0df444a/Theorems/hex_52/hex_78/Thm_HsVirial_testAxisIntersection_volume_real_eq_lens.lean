-- Prove2me | Theorems.hex_52.hex_78.Thm_HsVirial_testAxisIntersection_volume_real_eq_lens
-- name    : HsVirial.testAxisIntersection_volume_real_eq_lens
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:35:57.221494+00:00
-- url     : https://prove2.me/theorems/5278c0b8-3012-4636-a957-619f25d9098f
-- title:
--   Hs Virial: test Axis Intersection volume real eq lens
-- statement:
--   The Hs Virial construction uses the test Axis Intersection volume real eq lens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L471-L487
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L471-L487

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

theorem HsVirial.testAxisIntersection_volume_real_eq_lens (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (volume : Measure HS3).real
        (ball (0 : HS3) 1 ∩ ball (testAxis3 s 0) 1) =
      hardSphereLens s := by sorry
