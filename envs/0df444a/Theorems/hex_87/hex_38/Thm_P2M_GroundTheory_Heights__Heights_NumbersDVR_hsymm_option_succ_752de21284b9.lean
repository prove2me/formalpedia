-- Prove2me | Theorems.hex_87.hex_38.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_hsymm_option_succ_752de21284b9
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_hsymm_option_succ_752de21284b9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:52:52.414923+00:00
-- url     : https://prove2.me/theorems/8738542b-31a1-4425-ae04-ff09fa7ce300
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR hsymm option succ 752de21284b9: P2 M Ground Theory Heights  Heights Numbers DVR hsymm option succ 752de21284b9
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR hsymm option succ 752de21284b9 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR hsymm option succ 752de21284b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreClosureNumber.lean#L63-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreClosureNumber.lean#L63-L80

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_hsymm_option_succ_752de21284b9 (α : Type*) [Fintype α] [DecidableEq α] (c : ℕ) :
    hsymm (Option α) ℤ (c + 1) =
      X none * hsymm (Option α) ℤ c + rename some (hsymm α ℤ (c + 1)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«hsymm_option_succ» := P2M_GroundTheory_Heights__Heights_NumbersDVR_hsymm_option_succ_752de21284b9
