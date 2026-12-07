-- Prove2me | Theorems.hex_c6.hex_3c.Thm_GlobalTheory_CompanionTheory_SecToC_tM_tM
-- name    : GlobalTheory.CompanionTheory.SecToC.tM_tM
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:06:28.828517+00:00
-- url     : https://prove2.me/theorems/c63c58a6-9622-5801-95a7-e822f1cfaf9c
-- title:
--   Sec To C: t M t M
-- statement:
--   The Sec To C construction uses the t M t M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegralOfFubini.lean#L184-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegralOfFubini.lean#L184-L188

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

theorem GlobalTheory.CompanionTheory.SecToC.tM_tM (m m' : Matrix (Fin 3) (Fin 3) ℂ) (h : m * m' = 1) (p : E5) : tM m' (tM m p) = p := by sorry
