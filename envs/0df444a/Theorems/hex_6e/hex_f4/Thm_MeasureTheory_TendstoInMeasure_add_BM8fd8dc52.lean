-- Prove2me | Theorems.hex_6e.hex_f4.Thm_MeasureTheory_TendstoInMeasure_add_BM8fd8dc52
-- name    : MeasureTheory.TendstoInMeasure.add_BM8fd8dc52
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:50:59.764494+00:00
-- url     : https://prove2.me/theorems/6ef45b51-d7a8-4a43-b074-d49c9c0b84ed
-- title:
--   Measure Theory Tendsto In Measure: add
-- statement:
--   The source theorem `MeasureTheory.TendstoInMeasure.add` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ConvergenceInMeasure.lean#L20-L51

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Convergence in probability -/


open scoped ENNReal

open MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

theorem MeasureTheory.TendstoInMeasure.add_BM8fd8dc52 {ι E : Type*} [NormedAddCommGroup E]
    {f g : ι → Ω → E} {l₁ l₂ : Ω → E} {u : Filter ι}
    (hf : TendstoInMeasure μ f u l₁) (hg : TendstoInMeasure μ g u l₂) :
    TendstoInMeasure μ (fun n ω ↦ f n ω + g n ω) u (fun ω ↦ l₁ ω + l₂ ω) := by sorry
