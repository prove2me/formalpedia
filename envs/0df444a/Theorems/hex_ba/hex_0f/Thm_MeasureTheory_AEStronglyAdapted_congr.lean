-- Prove2me | Theorems.hex_ba.hex_0f.Thm_MeasureTheory_AEStronglyAdapted_congr
-- name    : MeasureTheory.AEStronglyAdapted.congr
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:35:44.390417+00:00
-- url     : https://prove2.me/theorems/ba0f9c79-0a84-5aff-8109-2f02d7b6fe32
-- title:
--   Measure Theory AEStrongly Adapted: congr
-- statement:
--   The source theorem `MeasureTheory.AEStronglyAdapted.congr` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Adapted.lean#L208-L210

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

theorem MeasureTheory.AEStronglyAdapted.congr (hX : AEStronglyAdapted X 𝓕 P) (h : X ≡ᵐ[P] Y) :
    AEStronglyAdapted Y 𝓕 P := by sorry
