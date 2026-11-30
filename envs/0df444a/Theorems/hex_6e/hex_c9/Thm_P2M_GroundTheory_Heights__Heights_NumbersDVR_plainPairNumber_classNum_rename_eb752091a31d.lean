-- Prove2me | Theorems.hex_6e.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_classNum_rename_eb752091a31d
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_classNum_rename_eb752091a31d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:15:11.546252+00:00
-- url     : https://prove2.me/theorems/6ec966ac-cc59-5645-b5ec-d2308f00d2f0
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number class Num rename eb752091a31d: P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number class Num rename eb752091a31d
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number class Num rename eb752091a31d construction uses the P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number class Num rename eb752091a31d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPlainPairNum.lean#L27-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPlainPairNum.lean#L27-L38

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_classNum_rename_eb752091a31d {σ τ : Type*} (e : σ → τ) (he : Function.Injective e) (cls : τ → K → ℤ)
    (H : MvPolynomial σ ℤ) (Q : List (K → ℤ)) (W : Ideal (MRing ι O)) :
    classNum cls (rename e H) Q W = classNum (cls ∘ e) H Q W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«plainPairNumber».«classNum_rename» := P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_classNum_rename_eb752091a31d
