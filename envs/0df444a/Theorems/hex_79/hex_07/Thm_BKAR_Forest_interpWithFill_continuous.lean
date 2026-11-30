-- Prove2me | Theorems.hex_79.hex_07.Thm_BKAR_Forest_interpWithFill_continuous
-- name    : BKAR.Forest.interpWithFill_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T08:22:54.942205+00:00
-- url     : https://prove2.me/theorems/79079a30-795a-5aee-a6a5-77d5e302dd35
-- title:
--   Forest: interp With Fill continuous
-- statement:
--   The Forest construction uses the interp With Fill continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/BKARForestFormula/blob/a07f44a534240fe6339558951dd78a19e4ef7c51/BKAR/Smoothness.lean#L306-L308
-- source:
--   https://github.com/scottnarmstrong/BKARForestFormula/blob/a07f44a534240fe6339558951dd78a19e4ef7c51/BKAR/Smoothness.lean#L306-L308

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.List.GetD
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_e1.hex_e9.Def_BKAR_PartialDeriv
import Definitions.hex_82.hex_9e.Def_BKAR_Smoothness
set_option autoImplicit false
open scoped ContDiff
open BKAR
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest
variable (F : Forest V)

theorem BKAR.Forest.interpWithFill_continuous (u : F.EdgeParam → ℝ) :
    Continuous (F.interpWithFill u) := by sorry
