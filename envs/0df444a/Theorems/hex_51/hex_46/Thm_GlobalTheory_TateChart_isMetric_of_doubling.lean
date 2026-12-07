-- Prove2me | Theorems.hex_51.hex_46.Thm_GlobalTheory_TateChart_isMetric_of_doubling
-- name    : GlobalTheory.TateChart.isMetric_of_doubling
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T19:34:24.756397+00:00
-- url     : https://prove2.me/theorems/51469a9d-ef94-52b5-8a36-b4016e920f16
-- title:
--   Tate Chart: is Metric of doubling
-- statement:
--   The Tate Chart construction uses the is Metric of doubling property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateWeightPeriodChart.lean#L23-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateWeightPeriodChart.lean#L23-L68

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_30.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubicalMetricStatement
import Definitions.hex_34.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareIsoIsometryCubicalStatement
import Definitions.hex_e4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicLogOnConvex
import Definitions.hex_16.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricRatioPeriodicConstantStatement
import Definitions.hex_c1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartLatticeInvarianceStatement
import Definitions.hex_c6.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartContinuousFibreStatement
import Definitions.hex_90.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLineBundlePeriodFramingStatement
import Definitions.hex_00.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTateMetricPeriodFormulaStatement
import Definitions.hex_37.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateWeightPeriodChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.TateChart
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (IsPeriodMap IsFactor IsBundleIso mulPullFactor transl mulN)

theorem GlobalTheory.TateChart.isMetric_of_doubling : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.IsPeriodMap B τ → Convex ℝ B → ∀ (j : Fl g → Pt E g → ℂ) (m : Pt E g → ℝ) (φ : Pt E g → ℂ), GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.IsFactor B τ (stdLat g) j → (∃ ι, GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.IsBundleIso B τ (stdLat g) (GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.mulPullFactor (-1) j) j ι) → InducesPolarisation B τ (stdLat g) j → GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.IsBundleIso B τ (stdLat g) (GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.mulPullFactor 2 j) (fun l P => j l P ^ 4) φ → (∀ P ∈ cov B g, 0 < m P) → (∀ l ∈ stdLat g, ∀ P ∈ cov B g, m (GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.transl τ l P) * ‖j l P‖ ^ 2 = m P) → (∀ b ∈ B, Continuous fun z => m (b, z)) → (∀ P ∈ cov B g, m (GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.mulN 2 P) = m P ^ 4 * ‖φ P‖ ^ 2) → IsMetric B τ (stdLat g) j m ∧ ChernIsFlat B τ m := by sorry
