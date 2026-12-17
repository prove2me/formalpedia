-- Prove2me | Theorems.hex_b4.hex_d6.Thm_GlobalTheory_HodgeInvGood_norm_apply_le_opNorm
-- name    : GlobalTheory.HodgeInvGood.norm_apply_le_opNorm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:16:36.377588+00:00
-- url     : https://prove2.me/theorems/b4d622ec-cc01-5284-9143-048c7e98b309
-- title:
--   Hodge Inv Good: norm apply le op Norm
-- statement:
--   The Hodge Inv Good construction uses the norm apply le op Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InvHodgeMetricGramMumfordGoodGrowthBoundaryChart.lean#L48-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InvHodgeMetricGramMumfordGoodGrowthBoundaryChart.lean#L48-L62

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_c4.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgePeriodGram
import Definitions.hex_80.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartBoundsOfSchurLemW
import Definitions.hex_8c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeMetricGramMatrixLocalHolomorphicImPart
import Definitions.hex_6a.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulInvMulPosSemidefUniformBoundStatement
import Definitions.hex_30.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurComplementBlockQuadraticLowerBoundStatement
import Definitions.hex_1e.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InvEntryNormLeOfSubSmulOnePosSemidefStatement
import Definitions.hex_45.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDetOfRealLeFactorialMulPowStatement
import Definitions.hex_0f.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernCurvatureInverseRealSymmetricGramStatement
import Definitions.hex_2e.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicDerivChernConnectionInverseSymmetricGStatement
import Definitions.hex_cf.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PoincareNormCoordinateVectorMulLengthLeFiveStatement
import Definitions.hex_2d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PuncturedPolydiscSumNegLogEqAndGeLogTwoStatement
import Definitions.hex_53.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InvHodgeMetricGramMumfordGoodGrowthBoundaryChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open Matrix
open scoped ComplexOrder Topology
open GlobalTheory GlobalTheory.HodgeInvGood
open GlobalTheory.HermFrame

theorem GlobalTheory.HodgeInvGood.norm_apply_le_opNorm {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ) (i j : Fin g) :
    ‖A i j‖ ≤ opNorm 1 1 A := by sorry
