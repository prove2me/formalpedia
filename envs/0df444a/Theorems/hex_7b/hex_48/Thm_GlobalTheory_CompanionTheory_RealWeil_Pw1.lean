-- Prove2me | Theorems.hex_7b.hex_48.Thm_GlobalTheory_CompanionTheory_RealWeil_Pw1
-- name    : GlobalTheory.CompanionTheory.RealWeil.Pw1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:12:54.052513+00:00
-- url     : https://prove2.me/theorems/7b484628-a5af-509b-a544-96187f6efe49
-- title:
--   Real Weil: Pw1
-- statement:
--   The Real Weil construction uses the Pw1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L548-L568
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L548-L568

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
open Filter Topology
open scoped FourierTransform

theorem GlobalTheory.CompanionTheory.RealWeil.Pw1 {b c d : ℝ} (hbc : b * c = -1) {Φ : ℂ → ℂ} (hΦ : Φ ∈ SchC) (z : ℂ) :
    rWR c d 0 (-b) Φ z = rWR 0 1 (-1) 0 (rWR 0 b c d Φ) z := by sorry
