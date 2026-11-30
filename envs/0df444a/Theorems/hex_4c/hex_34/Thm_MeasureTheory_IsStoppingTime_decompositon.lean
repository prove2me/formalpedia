-- Prove2me | Theorems.hex_4c.hex_34.Thm_MeasureTheory_IsStoppingTime_decompositon
-- name    : MeasureTheory.IsStoppingTime.decompositon
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:43:38.018522+00:00
-- url     : https://prove2.me/theorems/4c343a62-7536-4894-9dcc-94e76a64ef0a
-- title:
--   Measure Theory Is Stopping Time: decompositon
-- statement:
--   The source theorem `MeasureTheory.IsStoppingTime.decompositon` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/PredictableTime.lean#L133-L231

import Definitions.hex_d9.hex_a4.Def_BrownianMotion_StochasticIntegral_PredictableTime_F001

/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/


open ProbabilityTheory ENNReal Filter
open scoped Topology

open MeasureTheory

variable {ι Ω : Type*} [mΩ : MeasurableSpace Ω]
  {τ σ : Ω → WithTop ι} {A : Set Ω}

section Preorder

variable [Preorder ι] {𝓕 : Filtration ι mΩ}

variable [OrderBot ι]

end Preorder

variable [LinearOrder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ}

variable {mΩ} {P : Measure Ω}

theorem MeasureTheory.IsStoppingTime.decompositon
    [∀ ω (s : Set Ω), Decidable (ω ∈ s)] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] [IsFiniteMeasure P] (hτ : IsStoppingTime 𝓕 τ) :
    ∃ A, MeasurableSet[hτ.measurableSpace] A ∧ A ⊆ {ω | τ ω < ⊤} ∧
      IsAccessibleTime 𝓕 (A.piecewise τ (fun _ ↦ ⊤)) ∧
      IsInacessibleTime 𝓕 (Aᶜ.piecewise τ (fun _ ↦ ⊤)) P := by sorry
