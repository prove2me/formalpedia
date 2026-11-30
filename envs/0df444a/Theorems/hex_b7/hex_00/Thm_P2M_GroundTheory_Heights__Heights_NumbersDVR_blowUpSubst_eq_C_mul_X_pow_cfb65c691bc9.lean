-- Prove2me | Theorems.hex_b7.hex_00.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_blowUpSubst_eq_C_mul_X_pow_cfb65c691bc9
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_blowUpSubst_eq_C_mul_X_pow_cfb65c691bc9
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:13:02.082211+00:00
-- url     : https://prove2.me/theorems/b700d9d9-428e-5e22-a355-6a7684d5f3d6
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR blow Up Subst eq C mul X pow cfb65c691bc9: P2 M Ground Theory Heights  Heights Numbers DVR blow Up Subst eq C mul X pow cfb65c691bc9
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR blow Up Subst eq C mul X pow cfb65c691bc9 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR blow Up Subst eq C mul X pow cfb65c691bc9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpLocRingInj.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpLocRingInj.lean#L17-L22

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_blowUpSubst_eq_C_mul_X_pow_cfb65c691bc9 (P : Ideal (MRing ι R)) (u : J → MRing ι R) (v : Σ o, extIdx ι J o) :
    blowUpSubst P u v =
      Polynomial.C (blowUpEval P u (X v)) * Polynomial.X ^ (blockWeight (extIdx ι J) v none) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«blowUpSubst_eq_C_mul_X_pow» := P2M_GroundTheory_Heights__Heights_NumbersDVR_blowUpSubst_eq_C_mul_X_pow_cfb65c691bc9
