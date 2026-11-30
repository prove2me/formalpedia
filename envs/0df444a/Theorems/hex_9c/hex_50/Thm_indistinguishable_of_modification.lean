-- Prove2me | Theorems.hex_9c.hex_50.Thm_indistinguishable_of_modification
-- name    : indistinguishable_of_modification
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:36:08.090222+00:00
-- url     : https://prove2.me/theorems/9c50430d-4f63-4881-b989-06a362f7cd70
-- title:
--   indistinguishable of modification
-- statement:
--   The source theorem `indistinguishable_of_modification` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/StochasticProcesses.lean#L17-L28

import Mathlib.MeasureTheory.Measure.MeasureSpaceDef



open MeasureTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X Y : T → Ω → E}

open TopologicalSpace in
theorem indistinguishable_of_modification [TopologicalSpace E] [TopologicalSpace T]
    [SeparableSpace T] [T2Space E]
    (hX : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) (hY : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω)
    (h : ∀ t, X t =ᵐ[P] Y t) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by sorry
