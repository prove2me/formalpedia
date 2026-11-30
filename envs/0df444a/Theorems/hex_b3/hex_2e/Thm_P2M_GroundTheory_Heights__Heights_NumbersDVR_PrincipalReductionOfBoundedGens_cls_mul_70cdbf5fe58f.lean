-- Prove2me | Theorems.hex_b3.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_cls_mul_70cdbf5fe58f
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_cls_mul_70cdbf5fe58f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:16:15.732787+00:00
-- url     : https://prove2.me/theorems/b32e7c81-8307-5024-b987-bcbde061993f
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Principal Reduction Of Bounded Gens cls mul 70cdbf5fe58f: P2 M Ground Theory Heights  Heights Numbers DVR Principal Reduction Of Bounded Gens cls mul 70
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Principal Reduction Of Bounded Gens cls mul 70cdbf5fe58f construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Principal Reduction Of Bounded Gens cls mul 70cdbf5fe58f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPrincipalReductionOfBoundedGens.lean#L138-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPrincipalReductionOfBoundedGens.lean#L138-L143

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
variable {I}

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_cls_mul_70cdbf5fe58f {m n : ℕ} {x y : A} (hx : x ∈ I ^ m) (hy : y ∈ I ^ n) :
    cls I m x * cls I n y = cls I (m + n) (x * y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«PrincipalReductionOfBoundedGens».«cls_mul» := P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_cls_mul_70cdbf5fe58f
