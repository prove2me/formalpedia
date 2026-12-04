-- Prove2me | Theorems.hex_d6.hex_91.Thm_GlobalTheory_CompanionTheory_SchwartzMaj_exists_nonneg_schwartz_majorant
-- name    : GlobalTheory.CompanionTheory.SchwartzMaj.exists_nonneg_schwartz_majorant
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:08:26.829549+00:00
-- url     : https://prove2.me/theorems/d6917d5b-7876-5834-b6f8-4cc03a7d7c88
-- title:
--   Schwartz Maj: exists nonneg schwartz majorant
-- statement:
--   The Schwartz Maj construction uses the exists nonneg schwartz majorant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzExistsRealMajorant.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzExistsRealMajorant.lean#L8-L14

import Mathlib
import Definitions.hex_3c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNormTheta2TailLeOfLeOne
import Definitions.hex_7b.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzExistsRealMajorant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SchwartzMaj

theorem GlobalTheory.CompanionTheory.SchwartzMaj.exists_nonneg_schwartz_majorant (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : SchwartzMap E ℂ) :
    ∃ F : SchwartzMap E ℂ, ∀ x, (F x).im = 0 ∧ ‖f x‖ ≤ (F x).re := by sorry
