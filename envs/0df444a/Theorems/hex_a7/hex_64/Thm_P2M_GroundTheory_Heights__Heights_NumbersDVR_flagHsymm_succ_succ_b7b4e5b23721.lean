-- Prove2me | Theorems.hex_a7.hex_64.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_flagHsymm_succ_succ_b7b4e5b23721
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_flagHsymm_succ_succ_b7b4e5b23721
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:32:56.738294+00:00
-- url     : https://prove2.me/theorems/a764bf39-928f-475a-9ed0-c405effc54a2
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR flag Hsymm succ succ b7b4e5b23721: P2 M Ground Theory Heights  Heights Numbers DVR flag Hsymm succ succ b7b4e5b23721
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR flag Hsymm succ succ b7b4e5b23721 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR flag Hsymm succ succ b7b4e5b23721 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreClosureNumber.lean#L29-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreClosureNumber.lean#L29-L39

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_flagHsymm_succ_succ_b7b4e5b23721 (N n k c : ℕ) :
    flagHsymm N n (k + 1) (c + 1) =
      flagHsymm N n k (c + 1) + flagVar N n k * flagHsymm N n (k + 1) c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«flagHsymm_succ_succ» := P2M_GroundTheory_Heights__Heights_NumbersDVR_flagHsymm_succ_succ_b7b4e5b23721
