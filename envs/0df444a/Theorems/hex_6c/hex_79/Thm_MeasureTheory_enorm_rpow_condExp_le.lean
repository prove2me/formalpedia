-- Prove2me | Theorems.hex_6c.hex_79.Thm_MeasureTheory_enorm_rpow_condExp_le
-- name    : MeasureTheory.enorm_rpow_condExp_le
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:59:05.801512+00:00
-- url     : https://prove2.me/theorems/6c79ff77-12d6-468c-a40b-2bf69c012ecf
-- title:
--   Measure Theory: enorm rpow cond Exp le
-- statement:
--   The source theorem `MeasureTheory.enorm_rpow_condExp_le` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Jensen.lean#L50-L55

import Definitions.hex_20.hex_9c.Def_BrownianMotion_Auxiliary_ENNReal_F000_BM8fd8dc52
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Jensen's inequality for conditional expectations
-/


open MeasureTheory Filter ENNReal
open scoped NNReal

open MeasureTheory

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {s : Set E} {f : Ω → E} {φ : E → ℝ}

variable [IsFiniteMeasure μ]

theorem MeasureTheory.enorm_rpow_condExp_le {p : ℝ≥0∞} (one_le_p : 1 ≤ p) (p_ne_top : p ≠ ∞) (hf : MemLp f p μ) :
    ∀ᵐ ω ∂μ, ‖μ[f|m] ω‖ₑ ^ p.toReal ≤ .ofReal (μ[fun ω ↦ ‖f ω‖ ^ p.toReal|m] ω) := by sorry
