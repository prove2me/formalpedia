-- Prove2me | Theorems.hex_7b.hex_4c.Thm_GlobalTheory_CompanionTheory_UnitFrame_normSq_pos
-- name    : GlobalTheory.CompanionTheory.UnitFrame.normSq_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T12:19:48.862988+00:00
-- url     : https://prove2.me/theorems/7b4c665c-4443-470c-a320-4e849895962c
-- title:
--   Unit Frame: norm Sq pos
-- statement:
--   The Unit Frame construction uses the norm Sq pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryFramesPreserveNormSqSum.lean#L35-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryFramesPreserveNormSqSum.lean#L35-L45

import Mathlib
import Definitions.hex_4f.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryFramesPreserveNormSqSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitFrame

theorem GlobalTheory.CompanionTheory.UnitFrame.normSq_pos {m : ℕ} (hm : 1 ≤ m) (fr : GL (Fin m) ℂ) :
    0 < ∑ a, ‖((fr⁻¹).1 *ᵥ (Pi.single (⟨0, hm⟩ : Fin m) (1 : ℂ))) a‖ ^ 2 := by sorry
