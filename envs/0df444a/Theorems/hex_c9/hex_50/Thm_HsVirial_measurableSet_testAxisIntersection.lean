-- Prove2me | Theorems.hex_c9.hex_50.Thm_HsVirial_measurableSet_testAxisIntersection
-- name    : HsVirial.measurableSet_testAxisIntersection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:29:43.656128+00:00
-- url     : https://prove2.me/theorems/c950aae3-bb9f-5844-a957-7301b92e2c68
-- title:
--   Hs Virial: measurable Set test Axis Intersection
-- statement:
--   The Hs Virial construction uses the measurable Set test Axis Intersection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L87-L100
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L87-L100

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

theorem HsVirial.measurableSet_testAxisIntersection (s : ℝ) :
    MeasurableSet (testAxisIntersection s) := by sorry
