-- Prove2me | Theorems.hex_cc.hex_9d.Thm_GlobalTheory_CompanionTheory_EisensteinPoissonSummation_GS_add
-- name    : GlobalTheory.CompanionTheory.EisensteinPoissonSummation.GS_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:59:55.484994+00:00
-- url     : https://prove2.me/theorems/cc9d1f5a-c4bb-59d7-a881-2623aeb4a7f8
-- title:
--   Eisenstein Poisson Summation: GS add
-- statement:
--   The Eisenstein Poisson Summation construction uses the GS add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinCuspZeroFourierExpansion.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinCuspZeroFourierExpansion.lean#L32-L38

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

theorem GlobalTheory.CompanionTheory.EisensteinPoissonSummation.GS_add (r j : ℤ) (d : ℕ) (hd : 0 < d) : GS (r + j * d) d = GS r d := by sorry
