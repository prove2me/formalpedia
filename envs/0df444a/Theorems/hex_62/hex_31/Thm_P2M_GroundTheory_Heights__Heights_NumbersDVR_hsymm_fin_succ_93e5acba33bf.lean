-- Prove2me | Theorems.hex_62.hex_31.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_hsymm_fin_succ_93e5acba33bf
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_hsymm_fin_succ_93e5acba33bf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:52:53.010498+00:00
-- url     : https://prove2.me/theorems/62310282-8e57-561c-8e6f-900a02f742b4
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR hsymm fin succ 93e5acba33bf: P2 M Ground Theory Heights  Heights Numbers DVR hsymm fin succ 93e5acba33bf
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR hsymm fin succ 93e5acba33bf construction uses the P2 M Ground Theory Heights  Heights Numbers DVR hsymm fin succ 93e5acba33bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreClosureNumber.lean#L82-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreClosureNumber.lean#L82-L91

import Mathlib
import Definitions.hex_09.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagClosure
import Definitions.hex_9c.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagIndependenceAlgebra
import Definitions.hex_a8.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreClosureNumber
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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_hsymm_fin_succ_93e5acba33bf (k c : ℕ) :
    hsymm (Fin (k + 1)) ℤ (c + 1) =
      X (Fin.last k) * hsymm (Fin (k + 1)) ℤ c + rename Fin.castSucc (hsymm (Fin k) ℤ (c + 1)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«hsymm_fin_succ» := P2M_GroundTheory_Heights__Heights_NumbersDVR_hsymm_fin_succ_93e5acba33bf
