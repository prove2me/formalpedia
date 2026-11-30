-- Prove2me | Theorems.hex_88.hex_9b.Thm_HsVirial_hardSphereSeparatedPairRegion_real_volume_ratio
-- name    : HsVirial.hardSphereSeparatedPairRegion_real_volume_ratio
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:30:08.277487+00:00
-- url     : https://prove2.me/theorems/889bdc78-05b5-5651-bf3b-636b2d9c6e73
-- title:
--   Hs Virial: hard Sphere Separated Pair Region real volume ratio
-- statement:
--   The Hs Virial construction uses the hard Sphere Separated Pair Region real volume ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L859-L863
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L859-L863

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

theorem HsVirial.hardSphereSeparatedPairRegion_real_volume_ratio :
    (volume : Measure (HSPosition 3 × HSPosition 3)).real
        hardSphereSeparatedPairRegion =
      (17 / 32 : ℝ) * hardSphereKappa ^ 2 := by sorry
