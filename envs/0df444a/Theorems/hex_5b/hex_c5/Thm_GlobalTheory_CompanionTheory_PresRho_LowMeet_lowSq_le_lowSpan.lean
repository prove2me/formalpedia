-- Prove2me | Theorems.hex_5b.hex_c5.Thm_GlobalTheory_CompanionTheory_PresRho_LowMeet_lowSq_le_lowSpan
-- name    : GlobalTheory.CompanionTheory.PresRho.LowMeet.lowSq_le_lowSpan
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:06:27.694137+00:00
-- url     : https://prove2.me/theorems/5bc57808-21ef-5c8b-8a28-95e3fca94125
-- title:
--   Low Meet: low Sq le low Span
-- statement:
--   The Low Meet construction uses the low Sq le low Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LowSpanInfIdealLeSquareSpan.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LowSpanInfIdealLeSquareSpan.lean#L77-L80

import Mathlib
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Definitions.hex_27.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowSpanInfIdealLeSquareSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Automorphic.HarishChandra GlobalTheory.CompanionTheory.PresRho
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresRho GlobalTheory.CompanionTheory.PresRho.LowMeet
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.PresRho.LowMeet.lowSq_le_lowSpan : lowSq n ≤ lowSpan n := by sorry
