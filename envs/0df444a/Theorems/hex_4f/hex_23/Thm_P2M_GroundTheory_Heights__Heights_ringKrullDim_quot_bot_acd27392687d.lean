-- Prove2me | Theorems.hex_4f.hex_23.Thm_P2M_GroundTheory_Heights__Heights_ringKrullDim_quot_bot_acd27392687d
-- name    : P2M_GroundTheory_Heights__Heights_ringKrullDim_quot_bot_acd27392687d
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T23:32:05.216898+00:00
-- url     : https://prove2.me/theorems/4f235288-d563-4d40-ad7c-cd786d8e53c2
-- title:
--   P2 M Ground Theory Heights  Heights ring Krull Dim quot bot acd27392687d: P2 M Ground Theory Heights  Heights ring Krull Dim quot bot acd27392687d
-- statement:
--   The P2 M Ground Theory Heights  Heights ring Krull Dim quot bot acd27392687d construction uses the P2 M Ground Theory Heights  Heights ring Krull Dim quot bot acd27392687d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowForms/Statements.lean#L135-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowForms/Statements.lean#L135-L140

import Mathlib
import Definitions.hex_f0.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_Statements
import Definitions.hex_47.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_Statements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_ringKrullDim_quot_bot_acd27392687d (F : Type*) [Field F] (n : ℕ) :
    ringKrullDim (MvPolynomial (Fin n) F ⧸ (⊥ : Ideal (MvPolynomial (Fin n) F))) =
      ((n : ℕ) : WithBot ℕ∞) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ringKrullDim_quot_bot» := P2M_GroundTheory_Heights__Heights_ringKrullDim_quot_bot_acd27392687d
