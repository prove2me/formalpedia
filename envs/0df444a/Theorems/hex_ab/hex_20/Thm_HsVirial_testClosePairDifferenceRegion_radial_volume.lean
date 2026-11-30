-- Prove2me | Theorems.hex_ab.hex_20.Thm_HsVirial_testClosePairDifferenceRegion_radial_volume
-- name    : HsVirial.testClosePairDifferenceRegion_radial_volume
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:36:12.544668+00:00
-- url     : https://prove2.me/theorems/ab2078c5-e5c7-5071-8240-0ebcb890c809
-- title:
--   Hs Virial: test Close Pair Difference Region radial volume
-- statement:
--   The Hs Virial construction uses the test Close Pair Difference Region radial volume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L753-L823
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L753-L823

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

theorem HsVirial.testClosePairDifferenceRegion_radial_volume :
    (volume : Measure (HS3 × HS3)).real
        testClosePairDifferenceRegion =
      3 * hardSphereKappa *
        (∫ s in (0 : ℝ)..1, hardSphereLens s * s ^ 2) := by sorry
