-- Prove2me | Theorems.hex_a5.hex_3e.Thm_HsVirial_hardSphereSeparatedPairRegion_real_volume
-- name    : HsVirial.hardSphereSeparatedPairRegion_real_volume
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:37:15.597383+00:00
-- url     : https://prove2.me/theorems/a53e03b1-75cc-49b2-a81d-e2a4e2d05125
-- title:
--   Hs Virial: hard Sphere Separated Pair Region real volume
-- statement:
--   The Hs Virial construction uses the hard Sphere Separated Pair Region real volume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L853-L857
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L853-L857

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

theorem HsVirial.hardSphereSeparatedPairRegion_real_volume :
    (volume : Measure (HSPosition 3 × HSPosition 3)).real
        hardSphereSeparatedPairRegion =
      17 * Real.pi ^ 2 / 18 := by sorry
