-- Prove2me | Theorems.hex_97.hex_52.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_toFC_eq_zero_iff_f8eddabe7e76
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_toFC_eq_zero_iff_f8eddabe7e76
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:18:03.18641+00:00
-- url     : https://prove2.me/theorems/9752eecf-01c1-415c-a88a-7378cad699c2
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Principal Reduction Of Bounded Gens to FC eq zero iff f8eddabe7e76: P2 M Ground Theory Heights  Heights Numbers DVR Principal Reduction Of Bounded Gens
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Principal Reduction Of Bounded Gens to FC eq zero iff f8eddabe7e76 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Principal Reduction Of Bounded Gens to FC eq zero iff f8eddabe7e76 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPrincipalReductionOfBoundedGens.lean#L116-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPrincipalReductionOfBoundedGens.lean#L116-L118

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
variable {A : Type u} [CommRing A] [IsLocalRing A] (I : Ideal A)

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_toFC_eq_zero_iff_f8eddabe7e76 {g : reesAlgebra I} :
    toFC I g = 0 ↔ g ∈ Ideal.map (algebraMap A (reesAlgebra I)) (maximalIdeal A) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«PrincipalReductionOfBoundedGens».«toFC_eq_zero_iff» := P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_toFC_eq_zero_iff_f8eddabe7e76
