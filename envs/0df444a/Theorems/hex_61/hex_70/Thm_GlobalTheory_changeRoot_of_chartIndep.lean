-- Prove2me | Theorems.hex_61.hex_70.Thm_GlobalTheory_changeRoot_of_chartIndep
-- name    : GlobalTheory.changeRoot_of_chartIndep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:50:26.468568+00:00
-- url     : https://prove2.me/theorems/61706992-a05b-5103-90a7-56bb59de28ea
-- title:
--   Global Theory: change Root of chart Indep
-- statement:
--   The Global Theory construction uses the change Root of chart Indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ThetaChangeOfRepRootOfUnityOfChartIndependence.lean#L104-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ThetaChangeOfRepRootOfUnityOfChartIndependence.lean#L104-L135

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ReflexNormMulConj
import Definitions.hex_db.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsAnFibAllPoints
import Definitions.hex_e5.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PushforwardPreservesHarmonicPolynomialsAndLattic
import Definitions.hex_1d.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CmHostIdempotentTraceEqOne
import Definitions.hex_69.hex_11.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RatioMemRange
import Definitions.hex_bd.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueExistsUniqueNaturalOfLaws
import Definitions.hex_f7.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaValueWeightTriangularFrame
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_5b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaChangeOfRepRootOfUnityOfChartIndependence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict GlobalTheory.Phase GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence
open GlobalTheory

theorem GlobalTheory.changeRoot_of_chartIndep : Formalism.MainNotions.ModuliIntegralCharts.H1.ChartIndepSt2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)] (nab : NabV Xo c) (n : ℕ), ChangeRoot Xo c nab n := by sorry
