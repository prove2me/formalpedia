-- Prove2me | Theorems.hex_7f.hex_ff.Thm_GlobalTheory_CompanionTheory_EisensteinPoissonSummation_GS_norm_le
-- name    : GlobalTheory.CompanionTheory.EisensteinPoissonSummation.GS_norm_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:59:45.142223+00:00
-- url     : https://prove2.me/theorems/7fffadb0-9df8-58d7-ae24-fcdb0a05e19d
-- title:
--   Eisenstein Poisson Summation: GS norm le
-- statement:
--   The Eisenstein Poisson Summation construction uses the GS norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinCuspZeroFourierExpansion.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinCuspZeroFourierExpansion.lean#L22-L30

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

theorem GlobalTheory.CompanionTheory.EisensteinPoissonSummation.GS_norm_le (r : ℤ) (d : ℕ) : ‖GS r d‖ ≤ d := by sorry
