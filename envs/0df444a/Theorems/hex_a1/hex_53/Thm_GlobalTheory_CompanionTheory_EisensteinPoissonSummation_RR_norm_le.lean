-- Prove2me | Theorems.hex_a1.hex_53.Thm_GlobalTheory_CompanionTheory_EisensteinPoissonSummation_RR_norm_le
-- name    : GlobalTheory.CompanionTheory.EisensteinPoissonSummation.RR_norm_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:00:19.531926+00:00
-- url     : https://prove2.me/theorems/a153af94-cc0a-5b6d-bba5-149497b8b395
-- title:
--   Eisenstein Poisson Summation: RR norm le
-- statement:
--   The Eisenstein Poisson Summation construction uses the RR norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinCuspZeroFourierExpansion.lean#L40-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinCuspZeroFourierExpansion.lean#L40-L53

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_b2.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCuspZeroFourierExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open Complex
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisensteinPoissonSummation

theorem GlobalTheory.CompanionTheory.EisensteinPoissonSummation.RR_norm_le (n : ℤ) (d : ℕ) : ‖RR n d‖ ≤ (d : ℝ) ^ 2 := by sorry
