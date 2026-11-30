-- Prove2me | Theorems.hex_74.hex_00.Thm_HsVirial_testMeasurePreserving_split3
-- name    : HsVirial.testMeasurePreserving_split3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:29:43.624288+00:00
-- url     : https://prove2.me/theorems/7400da8e-e175-5631-8811-937aeac00e82
-- title:
--   Hs Virial: test Measure Preserving split3
-- statement:
--   The Hs Virial construction uses the test Measure Preserving split3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L26-L41
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L26-L41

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

theorem HsVirial.testMeasurePreserving_split3 : MeasurePreserving testSplit3 := by sorry
