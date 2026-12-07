-- Prove2me | Theorems.hex_9a.hex_2b.Thm_GlobalTheory_CompanionTheory_RealWeil_gauss_int
-- name    : GlobalTheory.CompanionTheory.RealWeil.gauss_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:12:47.483263+00:00
-- url     : https://prove2.me/theorems/9a2baf6c-df24-504a-809f-a0931b96c5ad
-- title:
--   Real Weil: gauss int
-- statement:
--   The Real Weil construction uses the gauss int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L172-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L172-L203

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

theorem GlobalTheory.CompanionTheory.RealWeil.gauss_int (ε t : ℝ) (hε : 0 < ε) (w : ℂ) :
    ∫ y, Complex.exp (-((ε * Complex.normSq y : ℝ) : ℂ)) * ee (t * Complex.normSq y + 2 * (conj w * y).re) ∂volC = Gs ε t w := by sorry
