-- Prove2me | Theorems.hex_ba.hex_a7.Thm_P2M_ChowFormHeightComparison__CF_C_cHess_two_mul_398f74d7a0ea
-- name    : P2M_ChowFormHeightComparison__CF_C_cHess_two_mul_398f74d7a0ea
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:35:29.528816+00:00
-- url     : https://prove2.me/theorems/baa78527-2590-4687-b66f-b8c484639c1b
-- title:
--   P2 M Chow Form Height Comparison  CF C c Hess two mul 398f74d7a0ea: P2 M Chow Form Height Comparison  CF C c Hess two mul 398f74d7a0ea
-- statement:
--   The P2 M Chow Form Height Comparison  CF C c Hess two mul 398f74d7a0ea construction uses the P2 M Chow Form Height Comparison  CF C c Hess two mul 398f74d7a0ea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IntegralBallPow.lean#L72-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IntegralBallPow.lean#L72-L111

import Definitions.hex_84.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeMapArea
import Definitions.hex_df.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeMapAreaOne
import Definitions.hex_1a.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaFormulaInj
import Definitions.hex_2c.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaFormulaInjSet
import Definitions.hex_b9.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaFormulaLocal
import Definitions.hex_86.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PChartGramMA
import Definitions.hex_9c.hex_96.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_CmpbHessAtAddConst
import Definitions.hex_97.hex_68.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IntegralBallPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MeasureTheory GroundTheory.Heights₂.Heights Metric Set Filter Topology Matrix
open ReciprocityTheory.L2DbarEstimates (V cHess wd wdb bas)
open ReciprocityTheory.ChartRestriction.G.Geo (cxHessian maDensity)
open scoped ENNReal ComplexOrder
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.C

theorem P2M_ChowFormHeightComparison__CF_C_cHess_two_mul_398f74d7a0ea {D : ℕ} {ψ : (Fin D → ℂ) → ℝ} {v : V D} (hψ : ContDiffAt ℝ 2 ψ v.ofLp) :
    cHess D (fun w => ((2 * ψ w.ofLp : ℝ) : ℂ)) v = (2 : ℂ) • cxHessian ψ v.ofLp := by sorry

alias «ChowFormHeightComparison₂».«CF».«C».«cHess_two_mul» := P2M_ChowFormHeightComparison__CF_C_cHess_two_mul_398f74d7a0ea
