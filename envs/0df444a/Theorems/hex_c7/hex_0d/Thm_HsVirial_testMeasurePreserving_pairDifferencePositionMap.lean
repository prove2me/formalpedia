-- Prove2me | Theorems.hex_c7.hex_0d.Thm_HsVirial_testMeasurePreserving_pairDifferencePositionMap
-- name    : HsVirial.testMeasurePreserving_pairDifferencePositionMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:36:06.775922+00:00
-- url     : https://prove2.me/theorems/c70d3a41-1d89-559f-9a63-610951189206
-- title:
--   Hs Virial: test Measure Preserving pair Difference Position Map
-- statement:
--   The Hs Virial construction uses the test Measure Preserving pair Difference Position Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L543-L559
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L543-L559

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

theorem HsVirial.testMeasurePreserving_pairDifferencePositionMap :
    MeasurePreserving testPairDifferencePositionMap
      (volume : Measure (HS3 × HS3)) (volume : Measure (HS3 × HS3)) := by sorry
