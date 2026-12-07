-- Prove2me | Theorems.hex_66.hex_ee.Thm_GlobalTheory_CompanionTheory_RealWeil_fubini_Fr
-- name    : GlobalTheory.CompanionTheory.RealWeil.fubini_Fr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:12:42.833038+00:00
-- url     : https://prove2.me/theorems/66ee7166-e7f6-569a-81ba-43b01cc55b4c
-- title:
--   Real Weil: fubini Fr
-- statement:
--   The Real Weil construction uses the fubini Fr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L205-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L205-L241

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

theorem GlobalTheory.CompanionTheory.RealWeil.fubini_Fr {K Ψ : ℂ → ℂ} (hK : Integrable K volC) (hKc : Continuous K) (hΨ : Ψ ∈ SchC) (z : ℂ) :
    ∫ y, K y * ee (2 * (conj z * y).re) * Fr Ψ y ∂volC =
      ∫ u, (∫ y, K y * ee (2 * (conj (z + u) * y).re) ∂volC) * Ψ u ∂volC := by sorry
