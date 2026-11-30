-- Prove2me | Theorems.hex_af.hex_0c.Thm_MeasureTheory_AEStronglyAdapted_prodMk
-- name    : MeasureTheory.AEStronglyAdapted.prodMk
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:35:57.695145+00:00
-- url     : https://prove2.me/theorems/af0c3319-6584-582c-a4b0-87b480280978
-- title:
--   Measure Theory AEStrongly Adapted: prod Mk
-- statement:
--   The source theorem `MeasureTheory.AEStronglyAdapted.prodMk` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Adapted.lean#L246-L250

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

theorem MeasureTheory.AEStronglyAdapted.prodMk {F : Type*} [TopologicalSpace F] {Y : ι → Ω → F}
    (hX : AEStronglyAdapted X 𝓕 P) (hY : AEStronglyAdapted Y 𝓕 P) :
    AEStronglyAdapted (fun t ω ↦ (X t ω, Y t ω)) 𝓕 P := by sorry
