-- Prove2me | Theorems.hex_66.hex_aa.Thm_MeasureTheory_Integrable_uniformIntegrable_condExp_u0027__p2m_6590b33fb48a
-- name    : MeasureTheory.Integrable.uniformIntegrable_condExp_u0027__p2m_6590b33fb48a
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:39:47.623077+00:00
-- url     : https://prove2.me/theorems/66aa909e-49bc-4be3-afac-d96ccf1a4a48
-- title:
--   Measure Theory Integrable: uniform Integrable cond Exp
-- statement:
--   The source theorem `MeasureTheory.Integrable.uniformIntegrable_condExp'` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Jensen.lean#L72-L121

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

set_option backward.isDefEq.respectTransparency false in

theorem MeasureTheory.Integrable.uniformIntegrable_condExp_u0027__p2m_6590b33fb48a {ι : Type*} {g : Ω → E}
    (hint : Integrable g μ) {ℱ : ι → MeasurableSpace Ω} (hℱ : ∀ i, ℱ i ≤ mΩ) :
    UniformIntegrable (fun i => μ[g|ℱ i]) 1 μ := by sorry
