-- Prove2me | Theorems.hex_ca.hex_0d.Thm_GlobalTheory_T_regular_representation_continuous
-- name    : GlobalTheory.T.regular_representation_continuous
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:19:44.452079+00:00
-- url     : https://prove2.me/theorems/ca0d4801-358d-57cb-8081-260ddae0395b
-- title:
--   T: regular representation continuous
-- statement:
--   The T construction uses the regular representation continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RegularRepresentationContinuousStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RegularRepresentationContinuousStatement.lean#L11-L12

import Mathlib
import Definitions.hex_b1.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularRepresentationContinuous
import Definitions.hex_41.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RwAppend
import Definitions.hex_47.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularRepresentationContinuousStatement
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

theorem GlobalTheory.T.regular_representation_continuous : ∀ (n : ℕ) [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure] (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V], Unimod → ∀ x : Lp V 2 μ, Continuous (fun h : G n => rR μ V h x) ∧ Continuous (fun y : G n => lT μ V y x) := by sorry
