-- Prove2me | Theorems.hex_c4.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_monomial_not_mem_of_isMultiHomog_fea45bbe08d2
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_monomial_not_mem_of_isMultiHomog_fea45bbe08d2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:13:08.7204+00:00
-- url     : https://prove2.me/theorems/c4e6a408-4c1d-54a0-8321-9ab0f330c8ea
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR exists monomial not mem of is Multi Homog fea45bbe08d2: P2 M Ground Theory Heights  Heights Numbers DVR exists monomial not mem of is Multi Homog fea45b
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR exists monomial not mem of is Multi Homog fea45bbe08d2 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR exists monomial not mem of is Multi Homog fea45bbe08d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpLocRingInj.lean#L106-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpLocRingInj.lean#L106-L123

import Mathlib
import Definitions.hex_43.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocMaxCut
import Definitions.hex_57.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocRingInj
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
open MvPolynomial
noncomputable section
universe u
variable {R : Type*} [CommRing R] {K : Type} [DecidableEq K] {ι : K → Type} {J : Type}

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_monomial_not_mem_of_isMultiHomog_fea45bbe08d2 {Q : Ideal (MRing (extIdx ι J) R)} (hQ : Q.IsPrime)
    (hrel : IsRelevant Q) {F : MRing (extIdx ι J) R} {b : Option K → ℕ} (hF : IsMultiHomog F b)
    (hF0 : F ≠ 0) : ∃ M : MRing (extIdx ι J) R, IsMultiHomog M b ∧ M ∉ Q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«exists_monomial_not_mem_of_isMultiHomog» := P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_monomial_not_mem_of_isMultiHomog_fea45bbe08d2
