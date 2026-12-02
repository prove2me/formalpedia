-- Prove2me | Theorems.hex_a8.hex_ee.Thm_LevelTowerAlt_exists_local_inverse
-- name    : LevelTowerAlt.exists_local_inverse
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:33:05.233081+00:00
-- url     : https://prove2.me/theorems/a8eee694-263d-5e08-94a0-42a567539b03
-- title:
--   Level Tower Alt: exists local inverse
-- statement:
--   The Level Tower Alt construction uses the exists local inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ContDiffAtSmoothOnProj.lean#L17-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ContDiffAtSmoothOnProj.lean#L17-L38

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_8c.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartLocalAnalyticTrivializationStatement
import Definitions.hex_d1.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHoloInjDerivInj
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
import Definitions.hex_89.hex_a2.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ContDiffAtSmoothOnProj
import Theorems.hex_2f.hex_81.Thm_P2M_GroundTheory_Heights__Heights_Regular_analyticAt_comp_symm_of_holoOn_7994d19dece0
import Theorems.hex_f4.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_Regular_contDiffAt_comp_symm_of_smoothOn_ea30a6a65011

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric
open scoped ContDiff
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open ReciprocityTheory.AnForm.M (FinHolAtlas IsCompatChart)
open GroundTheory.Heights₂.Heights.Regular (analyticAt_comp_symm_of_holoOn contDiffAt_comp_symm_of_smoothOn)
open LevelTowerAlt

theorem LevelTowerAlt.exists_local_inverse {m : ℕ} {f : (Fin m → ℂ) → Fin m → ℂ} {x : Fin m → ℂ} (hf : AnalyticAt ℂ f x)
    {U : Set (Fin m → ℂ)} (hU : U ∈ 𝓝 x) (hinj : Set.InjOn f U) :
    ∃ g : (Fin m → ℂ) → Fin m → ℂ, AnalyticAt ℂ g (f x) ∧ g (f x) = x ∧ (∀ᶠ y in 𝓝 (f x), f (g y) = y) ∧
      (∀ᶠ y in 𝓝 x, g (f y) = y) ∧ Function.Bijective (fderiv ℂ g (f x)) := by sorry
