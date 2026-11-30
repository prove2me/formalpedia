-- Prove2me | Theorems.hex_d9.hex_5e.Thm_LevelTowerAlt_continuousAt_of_holoOn
-- name    : LevelTowerAlt.continuousAt_of_holoOn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:51:49.29625+00:00
-- url     : https://prove2.me/theorems/d95ee7d5-9dcf-52ac-bf2e-82ec7d8eecab
-- title:
--   Level Tower Alt: continuous At of holo On
-- statement:
--   The Level Tower Alt construction uses the continuous At of holo On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/NonemptyComponentModel.lean#L63-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/NonemptyComponentModel.lean#L63-L75

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_a2.hex_09.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsAnalyticLogResolutionStatement
import Definitions.hex_1d.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MultiprojectivePointsNonemptyStatement
import Definitions.hex_b4.hex_e9.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_NonemptyComponentModel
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
variable {K : Type} {J : K → Type}

theorem LevelTowerAlt.continuousAt_of_holoOn {e : ℕ} {X : Type} [TopologicalSpace X] (A : ReciprocityTheory.AnForm.M.FinHolAtlas e X)
    {U : Set X} {g : X → ℂ} (hg : A.HoloOn U g) {x : X} (hx : x ∈ U) : ContinuousAt g x := by sorry
