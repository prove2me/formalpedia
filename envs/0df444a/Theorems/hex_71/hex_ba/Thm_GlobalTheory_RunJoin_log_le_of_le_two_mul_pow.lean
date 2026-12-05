-- Prove2me | Theorems.hex_71.hex_ba.Thm_GlobalTheory_RunJoin_log_le_of_le_two_mul_pow
-- name    : GlobalTheory.RunJoin.log_le_of_le_two_mul_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:26:42.213316+00:00
-- url     : https://prove2.me/theorems/71ba1864-1e6e-58b7-9734-d0adfab3e730
-- title:
--   Run Join: log le of le two mul pow
-- statement:
--   The Run Join construction uses the log le of le two mul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsAdmissibleThetaLatticeGenerators.lean#L54-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsAdmissibleThetaLatticeGenerators.lean#L54-L74

import Mathlib
import Definitions.hex_ec.hex_43.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_GrowthConstantBoundGcR
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_55.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PageTwoLeLAndSigns
import Definitions.hex_5c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PageRowsOfLe
import Definitions.hex_93.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightsBelow
import Definitions.hex_b2.hex_63.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LeExpOfLogLe
import Definitions.hex_ea.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LogLeOfLePowMulPow
import Definitions.hex_63.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLatticeWeightScalarNeZeroAndLogBounds
import Definitions.hex_6f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ScaledFamily
import Definitions.hex_42.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SupBoundsLeGeneratorConstantMulSize
import Definitions.hex_4b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LogTwoMulCountLeMulSize
import Definitions.hex_19.hex_85.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GamAtOfLawsCore
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SizePageRowsOfSizePageAt
import Definitions.hex_5a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LowerBoundAtFramesFamilyWithScaledThetaRulesStatement
import Definitions.hex_1d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortThetaFamilyWithBlockPolynomialRulesStatement
import Definitions.hex_47.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ScaledThetaLatticeGeneratorsNoCommonZeroStatement
import Definitions.hex_56.hex_93.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ScaledThetaLatticeLeSupLatticeEveryWeightStatement
import Definitions.hex_d0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_HarmonicGermValueChartIndependentStatement
import Definitions.hex_ae.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAdmissibleThetaLatticeGenerators
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RunJoin
open GlobalTheory.RunIn GlobalTheory.BlockTh
open GlobalTheory GlobalTheory.RunJoin

theorem GlobalTheory.RunJoin.log_le_of_le_two_mul_pow {N a b d m : ℕ} (hN0 : 0 < N) (hN : N ≤ 2 * (a ^ m * (d * b ^ m))) :
    Real.log N ≤ Real.log 2 + (m : ℝ) * (Real.log a + Real.log b) + Real.log d := by sorry
