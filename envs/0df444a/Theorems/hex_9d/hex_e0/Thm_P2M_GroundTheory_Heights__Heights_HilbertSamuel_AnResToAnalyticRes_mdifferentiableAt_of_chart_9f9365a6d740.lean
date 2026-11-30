-- Prove2me | Theorems.hex_9d.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_mdifferentiableAt_of_chart_9f9365a6d740
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_mdifferentiableAt_of_chart_9f9365a6d740
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:03:37.956784+00:00
-- url     : https://prove2.me/theorems/9de0189b-7e89-56be-84fe-2b1dc88b796a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel An Res To Analytic Res mdifferentiable At of chart 9f9365a6d740: P2 M Ground Theory Heights  Heights Hilbert Samuel An Res To Analytic Res mdifferent
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel An Res To Analytic Res mdifferentiable At of chart 9f9365a6d740 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel An Res To Analytic Res mdifferentiable At of chart 9f9365a6d740 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAnResToAnalyticRes.lean#L107-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAnResToAnalyticRes.lean#L107-L128

import Mathlib
import Definitions.hex_99.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAnResToAnalyticRes
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_01.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_EvalEqZeroOfAevalEqZero
import Definitions.hex_06.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiSymMeasure
import Definitions.hex_ad.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MemCoordIdealOfIsHomogeneous
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_0d.hex_45.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeIntB
import Definitions.hex_c2.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAnResToAnalyticRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Topology
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.AnResToAnalyticRes
set_option linter.unusedSectionVars false
variable {κ : Type} [Fintype κ]
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_mdifferentiableAt_of_chart_9f9365a6d740 [ChartedSpace (Fin e → ℂ) X] (A : FinHolAtlas e X)
    (hch : ∀ x, chartAt (Fin e → ℂ) x ∈ Set.range A.chart)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set X} {g : X → E}
    (hg : ∀ j, ∀ u ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' U,
      DifferentiableAt ℂ (g ∘ (A.chart j).symm) u)
    {x : X} (hx : x ∈ U) : MDifferentiableAt 𝓘(ℂ, Fin e → ℂ) 𝓘(ℂ, E) g x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AnResToAnalyticRes».«mdifferentiableAt_of_chart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_mdifferentiableAt_of_chart_9f9365a6d740
