-- Prove2me | Theorems.hex_79.hex_da.Thm_GlobalTheory_CompanionTheory_SecToC_jm_nonneg
-- name    : GlobalTheory.CompanionTheory.SecToC.jm_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:05:19.202906+00:00
-- url     : https://prove2.me/theorems/79da4c7e-f47f-54de-8b5d-1870afcf2975
-- title:
--   Sec To C: jm nonneg
-- statement:
--   The Sec To C construction uses the jm nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegralOfFubini.lean#L245-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegralOfFubini.lean#L245-L247

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_b0.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegralOfFubini
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecToC
open Ad3.K.LC Ad3.K.LC.B

theorem GlobalTheory.CompanionTheory.SecToC.jm_nonneg (N : ℕ) (h : M22) (t α β : ℂ) : 0 ≤ jm N h t α β := by sorry
