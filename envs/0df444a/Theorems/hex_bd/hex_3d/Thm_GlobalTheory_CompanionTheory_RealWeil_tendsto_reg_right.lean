-- Prove2me | Theorems.hex_bd.hex_3d.Thm_GlobalTheory_CompanionTheory_RealWeil_tendsto_reg_right
-- name    : GlobalTheory.CompanionTheory.RealWeil.tendsto_reg_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:12:44.434568+00:00
-- url     : https://prove2.me/theorems/bd3d71cc-0b5b-5b64-b76b-c3aec00ba55f
-- title:
--   Real Weil: tendsto reg right
-- statement:
--   The Real Weil construction uses the tendsto reg right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L338-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L338-L356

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

theorem GlobalTheory.CompanionTheory.RealWeil.tendsto_reg_right {t : ℝ} (ht : t ≠ 0) {Ψ : ℂ → ℂ} (hΨ : Integrable Ψ volC) (z : ℂ) :
    Tendsto (fun ε : ℝ => ∫ u, Gs ε t (z + u) * Ψ u ∂volC) (𝓝[>] 0)
      (𝓝 ((Complex.I / (t : ℂ)) * ∫ u, ee (-(Complex.normSq (z + u)) / t) * Ψ u ∂volC)) := by sorry
