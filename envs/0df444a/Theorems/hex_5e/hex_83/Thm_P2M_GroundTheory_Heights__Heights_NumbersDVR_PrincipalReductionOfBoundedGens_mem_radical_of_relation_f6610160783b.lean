-- Prove2me | Theorems.hex_5e.hex_83.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_mem_radical_of_relation_f6610160783b
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_mem_radical_of_relation_f6610160783b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:17:51.953676+00:00
-- url     : https://prove2.me/theorems/5e83215d-9078-5f65-a2ae-c21d5359bd99
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Principal Reduction Of Bounded Gens mem radical of relation f6610160783b: P2 M Ground Theory Heights  Heights Numbers DVR Principal Reduction Of Bounded
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Principal Reduction Of Bounded Gens mem radical of relation f6610160783b construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Principal Reduction Of Bounded Gens mem radical of relation f6610160783b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPrincipalReductionOfBoundedGens.lean#L17-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPrincipalReductionOfBoundedGens.lean#L17-L55

import Mathlib
import Definitions.hex_d1.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsPowReductionCut
import Definitions.hex_fa.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPrincipalReductionOfBoundedGens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
universe u
open Polynomial IsLocalRing
open GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
variable {S : Type*} [CommRing S]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_mem_radical_of_relation_f6610160783b (y z : S) (α D : ℕ) (c : ℕ → S) (hc0 : IsUnit (c 0))
    (h : y ^ α * ∑ i ∈ Finset.range (D + 1), c i * y ^ i * z ^ (D - i) = 0) :
    y ∈ (Ideal.span {y ^ (D + 1) + z * ∑ i ∈ Finset.range (D + 1), c i * y ^ i * z ^ (D - i)}).radical ∧
    z ∈ (Ideal.span {y ^ (D + 1) + z * ∑ i ∈ Finset.range (D + 1), c i * y ^ i * z ^ (D - i)}).radical := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«PrincipalReductionOfBoundedGens».«mem_radical_of_relation» := P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_mem_radical_of_relation_f6610160783b
