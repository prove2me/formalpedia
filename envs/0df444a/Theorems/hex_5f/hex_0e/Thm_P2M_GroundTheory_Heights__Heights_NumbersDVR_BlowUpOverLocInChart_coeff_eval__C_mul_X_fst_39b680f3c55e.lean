-- Prove2me | Theorems.hex_5f.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_coeff_eval__C_mul_X_fst_39b680f3c55e
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_coeff_eval__C_mul_X_fst_39b680f3c55e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:16:13.528483+00:00
-- url     : https://prove2.me/theorems/5f0ebfb7-a8ad-50ae-a720-e5708a0378bd
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc In Chart coeff eval  C mul X fst 39b680f3c55e: P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc In Chart coeff eval  C
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc In Chart coeff eval  C mul X fst 39b680f3c55e construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc In Chart coeff eval  C mul X fst 39b680f3c55e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocInChart.lean#L33-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocInChart.lean#L33-L57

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_coeff_eval__C_mul_X_fst_39b680f3c55e {B : Type*} [CommRing B] (f : R →+* B) (a : (Σ o, E o) → B)
    (p : MvPolynomial (Σ o, E o) R) (e : κ →₀ ℕ) :
    coeff e (eval₂ (C.comp f) (fun v => C (a v) * X v.1) p) =
      eval₂ f a (weightedHomogeneousComponent (blockWeight E) ⇑e p) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«BlowUpOverLocInChart».«coeff_eval₂_C_mul_X_fst» := P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_coeff_eval__C_mul_X_fst_39b680f3c55e
