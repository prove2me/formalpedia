-- Prove2me | Theorems.hex_d9.hex_31.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_eval__mul_fst_of_homog_ba674e59534a
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_eval__mul_fst_of_homog_ba674e59534a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:17:28.767512+00:00
-- url     : https://prove2.me/theorems/d931d43e-c238-485f-9a60-25eda57ddc68
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc In Chart eval  mul fst of homog ba674e59534a: P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc In Chart eval  mul fst o
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc In Chart eval  mul fst of homog ba674e59534a construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc In Chart eval  mul fst of homog ba674e59534a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocInChart.lean#L75-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocInChart.lean#L75-L89

import Mathlib
import Definitions.hex_40.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocFiniteCut
import Definitions.hex_99.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpModel
import Definitions.hex_6d.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingMem
import Definitions.hex_50.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocInChart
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
open GroundTheory.Heights₂.Heights.NumbersDVR.BlowUpOverLocInChart
variable {R : Type*} [CommRing R] {κ : Type*} [DecidableEq κ] {E : κ → Type*}

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_eval__mul_fst_of_homog_ba674e59534a [Fintype κ] {B : Type*} [CommRing B] (f : R →+* B)
    (x : (Σ o, E o) → B) (s : κ → B) {p : MvPolynomial (Σ o, E o) R} {b : κ → ℕ}
    (hp : IsWeightedHomogeneous (blockWeight E) p b) :
    eval₂ f (fun v => x v * s v.1) p = eval₂ f x p * ∏ o, s o ^ b o := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«BlowUpOverLocInChart».«eval₂_mul_fst_of_homog» := P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_eval__mul_fst_of_homog_ba674e59534a
