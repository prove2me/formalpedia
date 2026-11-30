-- Prove2me | Theorems.hex_d0.hex_79.Thm_P2M_ChowFormHeightComparison__CF_C_area_ball_39346b521d16
-- name    : P2M_ChowFormHeightComparison__CF_C_area_ball_39346b521d16
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:52:12.479935+00:00
-- url     : https://prove2.me/theorems/d0796c50-4dfd-5312-be7e-ec5eeb2efc61
-- title:
--   P2 M Chow Form Height Comparison  CF C area ball 39346b521d16: P2 M Chow Form Height Comparison  CF C area ball 39346b521d16
-- statement:
--   The P2 M Chow Form Height Comparison  CF C area ball 39346b521d16 construction uses the P2 M Chow Form Height Comparison  CF C area ball 39346b521d16 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IntegralBallPow.lean#L172-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IntegralBallPow.lean#L172-L199

import Definitions.hex_84.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeMapArea
import Definitions.hex_df.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeMapAreaOne
import Definitions.hex_1a.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaFormulaInj
import Definitions.hex_2c.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaFormulaInjSet
import Definitions.hex_b9.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaFormulaLocal
import Definitions.hex_86.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PChartGramMA
import Definitions.hex_9c.hex_96.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_CmpbHessAtAddConst
import Definitions.hex_97.hex_68.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IntegralBallPow
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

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

theorem P2M_ChowFormHeightComparison__CF_C_area_ball_39346b521d16 {n e : ℕ} {ι : Type} [Countable ι] {U D : ι → Set (Fin e → ℂ)}
    {v : ι → (Fin e → ℂ) → (Fin n → ℂ)} {F : EuclideanSpace ℂ (Fin n) → ℝ≥0∞}
    (hUD : ∀ i, IsOpen (U i) ∧ MeasurableSet (D i) ∧ D i ⊆ U i ∧ DifferentiableOn ℂ (v i) (U i))
    (hinj : Set.InjOn (fun q : ι × (Fin e → ℂ) × ℂ => q.2.2 • WithLp.toLp 2 (v q.1 q.2.1))
      {q | q.2.1 ∈ D q.1 ∧ q.2.2 ≠ 0}) (h0 : ∀ i, ∀ x ∈ D i, v i x ≠ 0)
    (hm : Measurable F) (hF : ∀ t : ℂ, t ≠ 0 → ∀ x, F (t • x) = F x) :
    ∫⁻ y in ball 0 1 ∩ (fun q : ι × (Fin e → ℂ) × ℂ => q.2.2 • WithLp.toLp 2 (v q.1 q.2.1)) ''
        {q | q.2.1 ∈ D q.1 ∧ q.2.2 ≠ 0}, F y ∂(Measure.hausdorffMeasure ((2 * (e + 1) : ℕ) : ℝ)) =
      Measure.hausdorffMeasure ((2 * (e + 1) : ℕ) : ℝ)
          {y : EuclideanSpace ℂ (Fin n) | ‖y‖ < 1 ∧ ∀ j : Fin n, e + 1 ≤ (j : ℕ) → y j = 0} *
        ∑' i, ∫⁻ x in D i, F (WithLp.toLp 2 (v i x)) * ENNReal.ofReal (fsDens (v i) x) := by sorry

alias «ChowFormHeightComparison₂».«CF».«C».«area_ball» := P2M_ChowFormHeightComparison__CF_C_area_ball_39346b521d16
