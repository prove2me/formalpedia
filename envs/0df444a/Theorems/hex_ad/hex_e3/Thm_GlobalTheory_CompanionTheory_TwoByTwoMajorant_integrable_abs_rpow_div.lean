-- Prove2me | Theorems.hex_ad.hex_e3.Thm_GlobalTheory_CompanionTheory_TwoByTwoMajorant_integrable_abs_rpow_div
-- name    : GlobalTheory.CompanionTheory.TwoByTwoMajorant.integrable_abs_rpow_div
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:09:24.126483+00:00
-- url     : https://prove2.me/theorems/ade3feb5-e805-5d25-944a-12573f12ba4f
-- title:
--   Two By Two Majorant: integrable abs rpow div
-- statement:
--   The Two By Two Majorant construction uses the integrable abs rpow div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwoByTwoMajorantIntegrable.lean#L10-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwoByTwoMajorantIntegrable.lean#L10-L54

import Mathlib
import Definitions.hex_94.hex_ed.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_ComplexMatrixMajorantIntegrable
import Definitions.hex_82.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwoByTwoMajorantIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwoByTwoMajorant

theorem GlobalTheory.CompanionTheory.TwoByTwoMajorant.integrable_abs_rpow_div {a : ℝ} (h1 : -1 < a) (h2 : a < 1) :
    Integrable (fun w : ℝ => |w| ^ a / (1 + |w|) ^ 2) := by sorry
