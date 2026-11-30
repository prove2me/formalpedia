-- Prove2me | Theorems.hex_93.hex_e3.Thm_GlobalTheory_CompanionTheory_ExpOneParam_continuous_expG_and_toM_inv
-- name    : GlobalTheory.CompanionTheory.ExpOneParam.continuous_expG_and_toM_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:04:37.370383+00:00
-- url     : https://prove2.me/theorems/93e331c5-6eba-465c-9376-0029d36e5203
-- title:
--   Exp One Param: continuous exp G and to M inv
-- statement:
--   The Exp One Param construction uses the continuous exp G and to M inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousExpGAndToMInv.lean#L7-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousExpGAndToMInv.lean#L7-L17

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_48.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousExpGAndToMInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ExpOneParam

theorem GlobalTheory.CompanionTheory.ExpOneParam.continuous_expG_and_toM_inv :
    ∀ (n : ℕ) (ε : Fin n → Bool) (Z : Matrix (Fin n) (Fin n) ℂ), Formalism.REAL.inG ε Z →
      Continuous (fun t : ℝ => Formalism.REAL.expG ε Z t) ∧
        ∀ t : ℝ, Formalism.REAL.toM (Formalism.REAL.expG ε Z t)⁻¹ = NormedSpace.exp (-((t : ℂ) • Z)) := by sorry
