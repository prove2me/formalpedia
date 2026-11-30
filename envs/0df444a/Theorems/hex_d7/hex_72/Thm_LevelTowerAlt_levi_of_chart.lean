-- Prove2me | Theorems.hex_d7.hex_72.Thm_LevelTowerAlt_levi_of_chart
-- name    : LevelTowerAlt.levi_of_chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:18:39.335439+00:00
-- url     : https://prove2.me/theorems/d77295c6-d67c-4767-868e-262f41436235
-- title:
--   Level Tower Alt: levi of chart
-- statement:
--   The Level Tower Alt construction uses the levi of chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/LeviNonnegSemipositiveLine.lean#L44-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/LeviNonnegSemipositiveLine.lean#L44-L98

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_b6.hex_00.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConeTangentLiftInChart
import Definitions.hex_41.hex_da.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConeTangentLiftInChartStatement
import Definitions.hex_83.hex_88.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ContDiffAtLogH
import Definitions.hex_e0.hex_d8.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LeviNonnegSemipositiveLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
open LevelTowerAlt
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {P : Ideal (MRing J)}

theorem LevelTowerAlt.levi_of_chart {n : ℕ} {Bd : Set ((Σ k, J k) → ℂ)} (χ : SncChart P n Bd) {A : HermLine J}
    (hA : IsSmoothHerm A) {t u : Fin n → ℂ} (ht : t ∈ Metric.ball (0 : Fin n → ℂ) 1) {c c' : K → ℂ}
    (hc : ∀ k, c k ≠ 0) {w : (Σ k, J k) → ℂ}
    (hw : torusSmul c⁻¹ w = fderiv ℂ χ.γ t u + torusSmul c' (χ.γ t)) :
    levi (fun z => Real.log (A.h z)) (torusSmul c (χ.γ t)) w = levi (fun t' => Real.log (A.h (χ.γ t'))) t u := by sorry
