-- Prove2me | Theorems.hex_5f.hex_c1.Thm_HsVirial_testMem_ball_sqrt_max_iff
-- name    : HsVirial.testMem_ball_sqrt_max_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:55.14075+00:00
-- url     : https://prove2.me/theorems/5fc165f8-f775-578d-94c2-bed38d144e77
-- title:
--   Hs Virial: test Mem ball sqrt max iff
-- statement:
--   The Hs Virial construction uses the test Mem ball sqrt max iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L283-L296
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L283-L296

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

theorem HsVirial.testMem_ball_sqrt_max_iff (t : ℝ) (z : HS2) :
    z ∈ ball (0 : HS2) (Real.sqrt (max 0 (1 - t ^ 2))) ↔
      t ^ 2 + ‖z‖ ^ 2 < 1 := by sorry
