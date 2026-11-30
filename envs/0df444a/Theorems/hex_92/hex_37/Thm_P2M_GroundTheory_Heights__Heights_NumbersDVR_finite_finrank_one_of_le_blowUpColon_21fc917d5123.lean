-- Prove2me | Theorems.hex_92.hex_37.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_finite_finrank_one_of_le_blowUpColon_21fc917d5123
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_finite_finrank_one_of_le_blowUpColon_21fc917d5123
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:10:48.148696+00:00
-- url     : https://prove2.me/theorems/923749ec-7f9d-572e-9a26-a73bfec3da6f
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR finite finrank one of le blow Up Colon 21fc917d5123: P2 M Ground Theory Heights  Heights Numbers DVR finite finrank one of le blow Up Colon 21fc917d5123
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR finite finrank one of le blow Up Colon 21fc917d5123 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR finite finrank one of le blow Up Colon 21fc917d5123 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocFinite.lean#L44-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocFinite.lean#L44-L106

import Mathlib
import Definitions.hex_40.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocFiniteCut
import Definitions.hex_56.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocFinite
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
variable {L : Type*} [Field L]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_finite_finrank_one_of_le_blowUpColon_21fc917d5123 (A B : Subring L) [IsNoetherianRing A] (hAB : A ≤ B)
    (I : Ideal A) (hI : I ≠ ⊥) (hfg : (blowUpColon L I).FG) (hle : ∀ f ∈ B, f ∈ blowUpColon L I) :
    letI := (Subring.inclusion hAB).toAlgebra
    Module.Finite A B ∧ Module.finrank A B = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«finite_finrank_one_of_le_blowUpColon» := P2M_GroundTheory_Heights__Heights_NumbersDVR_finite_finrank_one_of_le_blowUpColon_21fc917d5123
