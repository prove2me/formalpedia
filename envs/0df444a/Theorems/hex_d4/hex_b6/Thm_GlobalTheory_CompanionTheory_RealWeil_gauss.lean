-- Prove2me | Theorems.hex_d4.hex_b6.Thm_GlobalTheory_CompanionTheory_RealWeil_gauss
-- name    : GlobalTheory.CompanionTheory.RealWeil.gauss
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:12:38.762529+00:00
-- url     : https://prove2.me/theorems/d4b61a2b-aa4b-526a-8a3f-7768943440f4
-- title:
--   Real Weil: gauss
-- statement:
--   The Real Weil construction uses the gauss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L363-L405
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L363-L405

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

theorem GlobalTheory.CompanionTheory.RealWeil.gauss {t : ℝ} (ht : t ≠ 0) {Ψ : ℂ → ℂ} (hΨ : Ψ ∈ SchC) (z : ℂ) :
    ∫ y, ee (t * Complex.normSq y + 2 * (conj z * y).re) * Fr Ψ y ∂volC =
      (Complex.I / (t : ℂ)) * ∫ u, ee (-(Complex.normSq (z + u)) / t) * Ψ u ∂volC := by sorry
