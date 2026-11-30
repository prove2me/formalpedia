-- Prove2me | Theorems.hex_a2.hex_8d.Thm_MeasureTheory_Continuous_comp_aestronglyAdapted
-- name    : MeasureTheory.Continuous.comp_aestronglyAdapted
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:37:41.634064+00:00
-- url     : https://prove2.me/theorems/a28d48c6-deb5-4fe5-baa4-4ddf0820f086
-- title:
--   Measure Theory Continuous: comp aestrongly Adapted
-- statement:
--   The source theorem `MeasureTheory.Continuous.comp_aestronglyAdapted` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Adapted.lean#L235-L239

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

theorem MeasureTheory.Continuous.comp_aestronglyAdapted {F : Type*} [TopologicalSpace F] {g : E → F}
    (hg : Continuous g) (hX : AEStronglyAdapted X 𝓕 P) :
    AEStronglyAdapted (fun t ↦ g ∘ (X t)) 𝓕 P := by sorry
