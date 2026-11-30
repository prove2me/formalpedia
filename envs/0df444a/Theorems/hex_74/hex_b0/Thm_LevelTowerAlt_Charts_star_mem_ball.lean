-- Prove2me | Theorems.hex_74.hex_b0.Thm_LevelTowerAlt_Charts_star_mem_ball
-- name    : LevelTowerAlt.Charts.star_mem_ball
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:56:14.977129+00:00
-- url     : https://prove2.me/theorems/74b0a720-ffb3-57bb-aac3-7832f8c2b86d
-- title:
--   Charts: star mem ball
-- statement:
--   The Charts construction uses the star mem ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ContinuousAtOfHolo.lean#L88-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ContinuousAtOfHolo.lean#L88-L89

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_eb.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PParametricCircleIntegralAnalytic
import Definitions.hex_98.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviChartRegularityStatementHolds
import Definitions.hex_21.hex_8d.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ContinuousAtOfHolo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric Set
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm.M (FinHolAtlas IsCompatChart)
open LevelTowerAlt LevelTowerAlt.Charts
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {n : ℕ}
variable {P : Ideal (MRing J)} {γ : (Fin n → ℂ) → (Σ k, J k) → ℂ}

theorem LevelTowerAlt.Charts.star_mem_ball {t : Fin n → ℂ} {r : ℝ} : star t ∈ ball (0 : Fin n → ℂ) r ↔ t ∈ ball (0 : Fin n → ℂ) r := by sorry
