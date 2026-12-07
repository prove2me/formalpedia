-- Prove2me | Theorems.hex_d6.hex_7e.Thm_GlobalTheory_CompanionTheory_SecToC_det_matL
-- name    : GlobalTheory.CompanionTheory.SecToC.det_matL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:05:13.930906+00:00
-- url     : https://prove2.me/theorems/d67e4b43-0c23-591b-a63c-13b5df2f1e57
-- title:
--   Sec To C: det mat L
-- statement:
--   The Sec To C construction uses the det mat L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegralOfFubini.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegralOfFubini.lean#L42-L44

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

theorem GlobalTheory.CompanionTheory.SecToC.det_matL (v : Fin 2 → ℂ) : LinearMap.det (matL v) = (v 0 * v 1) ^ 2 := by sorry
