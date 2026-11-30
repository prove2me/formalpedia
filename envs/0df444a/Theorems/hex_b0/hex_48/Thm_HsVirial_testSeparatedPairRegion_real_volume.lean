-- Prove2me | Theorems.hex_b0.hex_48.Thm_HsVirial_testSeparatedPairRegion_real_volume
-- name    : HsVirial.testSeparatedPairRegion_real_volume
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:36:16.673983+00:00
-- url     : https://prove2.me/theorems/b0483c1e-b661-51cf-9a03-e3f752ee61a8
-- title:
--   Hs Virial: test Separated Pair Region real volume
-- statement:
--   The Hs Virial construction uses the test Separated Pair Region real volume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L840-L845
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L840-L845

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

theorem HsVirial.testSeparatedPairRegion_real_volume :
    (volume : Measure (HS3 × HS3)).real hardSphereSeparatedPairRegion =
      17 * Real.pi ^ 2 / 18 := by sorry
