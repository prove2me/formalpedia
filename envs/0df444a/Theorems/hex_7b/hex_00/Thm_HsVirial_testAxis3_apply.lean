-- Prove2me | Theorems.hex_7b.hex_00.Thm_HsVirial_testAxis3_apply
-- name    : HsVirial.testAxis3_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:29:48.001544+00:00
-- url     : https://prove2.me/theorems/7b00dd32-2bad-5219-bdd2-7c59f8d4bfad
-- title:
--   Hs Virial: test Axis3 apply
-- statement:
--   The Hs Virial construction uses the test Axis3 apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L45-L53
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L45-L53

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

theorem HsVirial.testAxis3_apply (s : ℝ) (y : HS2) :
    testAxis3 s y = MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
      (fun i => if i = 0 then s else
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm y (Fin.predAbove 0 i)) := by sorry
