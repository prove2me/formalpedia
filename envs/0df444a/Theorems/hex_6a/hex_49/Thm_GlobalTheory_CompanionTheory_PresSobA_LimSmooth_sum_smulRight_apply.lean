-- Prove2me | Theorems.hex_6a.hex_49.Thm_GlobalTheory_CompanionTheory_PresSobA_LimSmooth_sum_smulRight_apply
-- name    : GlobalTheory.CompanionTheory.PresSobA.LimSmooth.sum_smulRight_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:47:42.516256+00:00
-- url     : https://prove2.me/theorems/6a49f763-dace-5ecf-bff8-aa7b32a2182f
-- title:
--   Lim Smooth: sum smul Right apply
-- statement:
--   The Lim Smooth construction uses the sum smul Right apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformLimitRightDerivatives.lean#L57-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformLimitRightDerivatives.lean#L57-L60

import Mathlib
import Definitions.hex_41.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RwAppend
import Definitions.hex_b6.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartAndRightWordsSmooth
import Definitions.hex_67.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeRightBasisExpansionStatement
import Definitions.hex_5b.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedDerivativeSystemSmoothStatement
import Definitions.hex_f4.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformLimitRightDerivatives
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresSobA GlobalTheory.CompanionTheory.PresSobA.LimSmooth

theorem GlobalTheory.CompanionTheory.PresSobA.LimSmooth.sum_smulRight_apply {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {ι : Type} [Fintype ι] (B : ι → CLof (Mat n) ℝ) (c : ι → V) (v : Mat n) :
    (∑ q, (B q).smulRight (c q) : CLof (Mat n) V) v = ∑ q, B q v • c q := by sorry
