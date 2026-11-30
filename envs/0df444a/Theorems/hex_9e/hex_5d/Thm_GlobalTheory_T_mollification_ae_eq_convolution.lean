-- Prove2me | Theorems.hex_9e.hex_5d.Thm_GlobalTheory_T_mollification_ae_eq_convolution
-- name    : GlobalTheory.T.mollification_ae_eq_convolution
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:44:09.700313+00:00
-- url     : https://prove2.me/theorems/9e5d7e9c-a7ec-5c56-8a1c-14fb6c6fcacb
-- title:
--   T: mollification ae eq convolution
-- statement:
--   The T construction uses the mollification ae eq convolution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MollificationAeEqConvolutionStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MollificationAeEqConvolutionStatement.lean#L11-L12

import Mathlib
import Definitions.hex_72.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MollificationAeEqConvolution
import Definitions.hex_41.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RwAppend
import Definitions.hex_9d.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MollificationAeEqConvolutionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc GlobalTheory.CompanionTheory.PresSobA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mollification_ae_eq_convolution : ∀ (n : ℕ) [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure] (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V], Unimod → ∀ φ : Mat n → ℝ, IsTest φ → ∀ x : Lp V 2 μ, (fun y : G n => Mol μ φ (⇑x) y.val) =ᵐ[μ] lConv μ V φ x := by sorry
