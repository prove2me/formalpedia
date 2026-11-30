-- Prove2me | Theorems.hex_b0.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_eval__C_mul_X_fst_of_homog_25accdb7f473
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_eval__C_mul_X_fst_of_homog_25accdb7f473
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:16:22.414656+00:00
-- url     : https://prove2.me/theorems/b0c19af9-da77-510a-b3ab-3f04ed424986
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc In Chart eval  C mul X fst of homog 25accdb7f473: P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc In Chart eval  C mul
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc In Chart eval  C mul X fst of homog 25accdb7f473 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc In Chart eval  C mul X fst of homog 25accdb7f473 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocInChart.lean#L59-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocInChart.lean#L59-L73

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_eval__C_mul_X_fst_of_homog_25accdb7f473 [Fintype κ] {B : Type*} [CommRing B] (f : R →+* B)
    (a : (Σ o, E o) → B) {p : MvPolynomial (Σ o, E o) R} {b : κ → ℕ}
    (hp : IsWeightedHomogeneous (blockWeight E) p b) :
    eval₂ (C.comp f) (fun v => C (a v) * X v.1) p =
      monomial (Finsupp.equivFunOnFinite.symm b) (eval₂ f a p) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«BlowUpOverLocInChart».«eval₂_C_mul_X_fst_of_homog» := P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_eval__C_mul_X_fst_of_homog_25accdb7f473
