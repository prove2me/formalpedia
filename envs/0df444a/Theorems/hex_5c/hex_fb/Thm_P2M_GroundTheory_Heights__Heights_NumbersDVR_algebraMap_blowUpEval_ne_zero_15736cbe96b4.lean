-- Prove2me | Theorems.hex_5c.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_algebraMap_blowUpEval_ne_zero_15736cbe96b4
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_algebraMap_blowUpEval_ne_zero_15736cbe96b4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:12:17.466074+00:00
-- url     : https://prove2.me/theorems/5cfb98ae-f31d-59c7-81a9-7abd38be8540
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR algebra Map blow Up Eval ne zero 15736cbe96b4: P2 M Ground Theory Heights  Heights Numbers DVR algebra Map blow Up Eval ne zero 15736cbe96b4
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR algebra Map blow Up Eval ne zero 15736cbe96b4 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR algebra Map blow Up Eval ne zero 15736cbe96b4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpLocRingInj.lean#L65-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpLocRingInj.lean#L65-L70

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_algebraMap_blowUpEval_ne_zero_15736cbe96b4 {P : Ideal (MRing ι R)} [P.IsPrime] {u : J → MRing ι R}
    {Q : Ideal (MRing (extIdx ι J) R)} (hle : blowUpOf P u ≤ Q) {G : MRing (extIdx ι J) R}
    {b : Option K → ℕ} (hG : IsMultiHomog G b) (hGQ : G ∉ Q) :
    algebraMap (MRing ι R ⧸ P) (FractionRing (MRing ι R ⧸ P)) (blowUpEval P u G) ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«algebraMap_blowUpEval_ne_zero» := P2M_GroundTheory_Heights__Heights_NumbersDVR_algebraMap_blowUpEval_ne_zero_15736cbe96b4
