-- Prove2me | Theorems.hex_79.hex_3d.Thm_LevelTowerAlt_Charts_sec_diff
-- name    : LevelTowerAlt.Charts.sec_diff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:58:21.944122+00:00
-- url     : https://prove2.me/theorems/793d2067-3101-55ad-94f9-bee5fa18b2cf
-- title:
--   Charts: sec diff
-- statement:
--   The Charts construction uses the sec diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ContinuousAtOfHolo.lean#L109-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ContinuousAtOfHolo.lean#L109-L174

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

theorem LevelTowerAlt.Charts.sec_diff (M : CxModel P n) (L : HermLine J) {U U' : Set M.Xc} (hU : IsOpen U) (hU' : IsOpen U')
    {s s' : M.Xc → (Σ k, J k) → ℂ} (hs : ∀ y ∈ U, s y ∈ mcPts P ∧ M.proj (s y) = y)
    (hs' : ∀ y ∈ U', s' y ∈ mcPts P ∧ M.proj (s' y) = y) (hh : ∀ p, M.atlas.HoloOn U fun y => s y p)
    (hh' : ∀ p, M.atlas.HoloOn U' fun y => s' y p) {y : M.Xc} (hy' : y ∈ U ∩ U') :
    ∃ W : Set M.Xc, IsOpen W ∧ y ∈ W ∧ ∃ G : M.Xc → ℂ, M.atlas.HoloOn W G ∧
      ∀ z ∈ W ∩ U ∩ U', Real.log (L.h (s z)) - Real.log (L.h (s' z)) = (G z).re := by sorry
