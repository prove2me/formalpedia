-- Prove2me | Theorems.hex_8b.hex_83.Thm_GlobalTheory_CompanionTheory_RealWeil_sgR_mul_abs_inv
-- name    : GlobalTheory.CompanionTheory.RealWeil.sgR_mul_abs_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:12:18.020494+00:00
-- url     : https://prove2.me/theorems/8b833a8f-bb1b-533e-96c8-eb55c8836c5d
-- title:
--   Real Weil: sg R mul abs inv
-- statement:
--   The Real Weil construction uses the sg R mul abs inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L77-L80

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_f2.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierTransformMatrixSpaceInvolution
import Definitions.hex_67.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilRepresentationHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Ad3.K Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealWeil

theorem GlobalTheory.CompanionTheory.RealWeil.sgR_mul_abs_inv {a : ℝ} (ha : a ≠ 0) : sgR a * ((|a|⁻¹ : ℝ) : ℂ) = ((a⁻¹ : ℝ) : ℂ) := by sorry
