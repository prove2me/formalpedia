-- Prove2me | Theorems.hex_b6.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_blowUpEval_ne_zero_of_not_mem_65ba694f802b
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_blowUpEval_ne_zero_of_not_mem_65ba694f802b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:31:33.172037+00:00
-- url     : https://prove2.me/theorems/b63a026f-bc17-4541-b5b3-386c3c9d683b
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR blow Up Eval ne zero of not mem 65ba694f802b: P2 M Ground Theory Heights  Heights Numbers DVR blow Up Eval ne zero of not mem 65ba694f802b
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR blow Up Eval ne zero of not mem 65ba694f802b construction uses the P2 M Ground Theory Heights  Heights Numbers DVR blow Up Eval ne zero of not mem 65ba694f802b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocPointLoc.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocPointLoc.lean#L18-L28

import Mathlib
import Definitions.hex_1a.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocPointLoc
import Definitions.hex_ac.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocRingIso
import Definitions.hex_52.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingIsLocal
import Definitions.hex_6d.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingMem
import Definitions.hex_ab.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_LiftFormNotMemBlowUpOf
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_ce.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocPointLoc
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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_blowUpEval_ne_zero_of_not_mem_65ba694f802b {K : Type} [DecidableEq K] {ι : K → Type} {J : Type} {O : Type u}
    [CommRing O] {P : Ideal (MRing ι O)} [P.IsPrime] {u : J → MRing ι O} {F : MRing (extIdx ι J) O}
    {b : Option K → ℕ} (hF : IsMultiHomog F b) (hFb : F ∉ blowUpOf P u) :
    algebraMap (MRing ι O ⧸ P) (FractionRing (MRing ι O ⧸ P)) (blowUpEval P u F) ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«blowUpEval_ne_zero_of_not_mem» := P2M_GroundTheory_Heights__Heights_NumbersDVR_blowUpEval_ne_zero_of_not_mem_65ba694f802b
