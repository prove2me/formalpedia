-- Prove2me | Theorems.hex_a9.hex_0e.Thm_GlobalTheory_CompanionTheory_RealWeil_rWR_zero
-- name    : GlobalTheory.CompanionTheory.RealWeil.rWR_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:12:59.99634+00:00
-- url     : https://prove2.me/theorems/a90e2868-79f1-572e-873d-7e01b9d917b7
-- title:
--   Real Weil: r WR zero
-- statement:
--   The Real Weil construction uses the r WR zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L35-L37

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

theorem GlobalTheory.CompanionTheory.RealWeil.rWR_zero (a b d : ℝ) (Φ : ℂ → ℂ) (z : ℂ) :
    rWR a b 0 d Φ z = ee (a * b * Complex.normSq z) * sgR a * ((|a| : ℝ) : ℂ) * Φ ((a : ℂ) * z) := by sorry
