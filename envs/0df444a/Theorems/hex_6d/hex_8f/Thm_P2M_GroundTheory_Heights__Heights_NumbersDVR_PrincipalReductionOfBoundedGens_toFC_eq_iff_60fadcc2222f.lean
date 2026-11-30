-- Prove2me | Theorems.hex_6d.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_toFC_eq_iff_60fadcc2222f
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_toFC_eq_iff_60fadcc2222f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:17:51.966135+00:00
-- url     : https://prove2.me/theorems/6d8f7b80-11f5-5ae1-824d-0f2d91738da6
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Principal Reduction Of Bounded Gens to FC eq iff 60fadcc2222f: P2 M Ground Theory Heights  Heights Numbers DVR Principal Reduction Of Bounded Gens to FC
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Principal Reduction Of Bounded Gens to FC eq iff 60fadcc2222f construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Principal Reduction Of Bounded Gens to FC eq iff 60fadcc2222f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPrincipalReductionOfBoundedGens.lean#L120-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPrincipalReductionOfBoundedGens.lean#L120-L122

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_toFC_eq_iff_60fadcc2222f {g h : reesAlgebra I} :
    toFC I g = toFC I h ↔ g - h ∈ Ideal.map (algebraMap A (reesAlgebra I)) (maximalIdeal A) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«PrincipalReductionOfBoundedGens».«toFC_eq_iff» := P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_toFC_eq_iff_60fadcc2222f
