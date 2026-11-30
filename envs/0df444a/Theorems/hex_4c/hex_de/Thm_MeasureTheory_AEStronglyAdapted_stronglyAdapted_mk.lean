-- Prove2me | Theorems.hex_4c.hex_de.Thm_MeasureTheory_AEStronglyAdapted_stronglyAdapted_mk
-- name    : MeasureTheory.AEStronglyAdapted.stronglyAdapted_mk
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:36:03.094391+00:00
-- url     : https://prove2.me/theorems/4cde9160-9167-5b23-b189-ff191f2b2150
-- title:
--   Measure Theory AEStrongly Adapted: strongly Adapted mk
-- statement:
--   The source theorem `MeasureTheory.AEStronglyAdapted.stronglyAdapted_mk` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Adapted.lean#L224-L225

import Definitions.hex_ea.hex_57.Def_BrownianMotion_Auxiliary_Adapted_F001



open Filter Set TopologicalSpace Function MeasureTheory
open scoped NNReal ENNReal Topology

open MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace β]

variable [TopologicalSpace ι] [LinearOrder ι] [OrderTopology ι] [SecondCountableTopology ι]
  [MeasurableSpace ι] [OpensMeasurableSpace ι] [PseudoMetrizableSpace β] {X : ι → Ω → β}
  {τ : Ω → WithTop ι} {n : ι}



variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} [Preorder ι] {𝓕 : Filtration ι mΩ}
  {X Y : ι → Ω → E} {P : Measure Ω} [TopologicalSpace E]

theorem MeasureTheory.AEStronglyAdapted.stronglyAdapted_mk (hX : AEStronglyAdapted X 𝓕 P) :
    StronglyAdapted 𝓕 (hX.mk X) := by sorry
