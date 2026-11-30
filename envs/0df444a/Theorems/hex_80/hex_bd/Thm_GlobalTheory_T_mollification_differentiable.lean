-- Prove2me | Theorems.hex_80.hex_bd.Thm_GlobalTheory_T_mollification_differentiable
-- name    : GlobalTheory.T.mollification_differentiable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:44:11.759182+00:00
-- url     : https://prove2.me/theorems/80bd6d3b-9e90-52fe-a988-9a6fb2663b54
-- title:
--   T: mollification differentiable
-- statement:
--   The T construction uses the mollification differentiable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MollificationDifferentiableStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MollificationDifferentiableStatement.lean#L11-L12

import Mathlib
import Definitions.hex_02.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MollificationDifferentiable
import Definitions.hex_41.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RwAppend
import Definitions.hex_55.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MollificationDifferentiableStatement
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

theorem GlobalTheory.T.mollification_differentiable : ∀ (n : ℕ) [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure] (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V], Unimod → ∀ φ : Mat n → ℝ, IsTest φ → ∀ x : Lp V 2 μ, ∀ z ∈ GLs n, DifferentiableAt ℝ (Mol μ φ (⇑x)) z := by sorry
