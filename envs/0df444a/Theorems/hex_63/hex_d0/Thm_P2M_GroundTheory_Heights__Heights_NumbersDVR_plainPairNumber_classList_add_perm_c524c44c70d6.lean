-- Prove2me | Theorems.hex_63.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_classList_add_perm_c524c44c70d6
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_classList_add_perm_c524c44c70d6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:14:26.373858+00:00
-- url     : https://prove2.me/theorems/63d0cb53-35ab-559c-988b-b5aa35784b6b
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number class List add perm c524c44c70d6: P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number class List add perm c524c44c70d6
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number class List add perm c524c44c70d6 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number class List add perm c524c44c70d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPlainPairNum.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPlainPairNum.lean#L49-L52

import Mathlib
import Definitions.hex_87.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitTer
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_c9.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPairNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.plainPairNumber
variable {K : Type} [DecidableEq K] {ι : K → Type}
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
omit [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_classList_add_perm_c524c44c70d6 {σ : Type*} (cls : σ → K → ℤ) (μ ν : σ →₀ ℕ) :
    (classList cls (μ + ν)).Perm (classList cls μ ++ classList cls ν) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«plainPairNumber».«classList_add_perm» := P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_classList_add_perm_c524c44c70d6
