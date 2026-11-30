-- Prove2me | Theorems.hex_53.hex_1d.Thm_MeasureTheory_VectorMeasure_measurable_of_measurable_coe
-- name    : MeasureTheory.VectorMeasure.measurable_of_measurable_coe
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:55:08.146029+00:00
-- url     : https://prove2.me/theorems/531d143b-da85-5e9c-8bf8-018ca15ab1de
-- title:
--   Measure Theory Vector Measure: measurable of measurable coe
-- statement:
--   The source theorem `MeasureTheory.VectorMeasure.measurable_of_measurable_coe` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/MonotoneProcess.lean#L223-L229

import Definitions.hex_b6.hex_98.Def_BrownianMotion_StochasticIntegral_MonotoneProcess_F003

/-
Copyright (c) 2026 Yongxi Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yongxi Lin
-/

/-! # The Keneral Associated with a Process

-/


open MeasureTheory Filter Function Set Topology ProbabilityTheory
open scoped ENNReal

variable {ι Ω E : Type*} [TopologicalSpace ι] [LinearOrder ι] {a b : ι}
variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}
variable {X : ι → Ω → ℝ} {Y : ι → Ω → E}

section StieltjesKernel

variable [OrderTopology ι] [DenselyOrdered ι]

variable [MeasurableSpace ι] [BorelSpace ι] [CompactIccSpace ι] [SecondCountableTopology ι]

end StieltjesKernel

open MeasureTheory.VectorMeasure

variable {ι : Type*} [MeasurableSpace ι]
variable [AddCommMonoid E] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]

theorem MeasureTheory.VectorMeasure.measurable_of_measurable_coe {f : Ω → VectorMeasure ι E}
    (h : ∀ (s : Set ι), MeasurableSet s → Measurable fun ω => f ω s) :
    Measurable f := by sorry
