-- Prove2me | Theorems.hex_c9.hex_28.Thm_MeasureTheory_AEStronglyAdapted_const
-- name    : MeasureTheory.AEStronglyAdapted.const
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:35:53.756769+00:00
-- url     : https://prove2.me/theorems/c9283cf9-ca52-55de-a697-b8b73e99e1bf
-- title:
--   Measure Theory AEStrongly Adapted: const
-- statement:
--   The source theorem `MeasureTheory.AEStronglyAdapted.const` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Adapted.lean#L216-L217

import Definitions.hex_a9.hex_fe.Def_BrownianMotion_Auxiliary_Adapted_F000



open Filter Set TopologicalSpace Function MeasureTheory
open scoped NNReal ENNReal Topology

open MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace β]

variable [TopologicalSpace ι] [LinearOrder ι] [OrderTopology ι] [SecondCountableTopology ι]
  [MeasurableSpace ι] [OpensMeasurableSpace ι] [PseudoMetrizableSpace β] {X : ι → Ω → β}
  {τ : Ω → WithTop ι} {n : ι}



variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} [Preorder ι] {𝓕 : Filtration ι mΩ}
  {X Y : ι → Ω → E} {P : Measure Ω} [TopologicalSpace E]

theorem MeasureTheory.AEStronglyAdapted.const {c : E} : AEStronglyAdapted (fun _ _ ↦ c) 𝓕 P := by sorry
