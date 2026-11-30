-- Prove2me | Theorems.hex_c3.hex_15.Thm_P2M_LevelTowerAlt_Comparison__holo_comp_337e2316ab0d
-- name    : P2M_LevelTowerAlt_Comparison__holo_comp_337e2316ab0d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:43:28.69822+00:00
-- url     : https://prove2.me/theorems/c31555c6-4a30-5d70-9a17-e8967ccac152
-- title:
--   P2 M Level Tower Alt Comparison  holo comp 337e2316ab0d: P2 M Level Tower Alt Comparison  holo comp 337e2316ab0d
-- statement:
--   The P2 M Level Tower Alt Comparison  holo comp 337e2316ab0d construction uses the P2 M Level Tower Alt Comparison  holo comp 337e2316ab0d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsPshPull.lean#L27-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsPshPull.lean#L27-L38

import Mathlib
import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_3b.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviPullEq
import Definitions.hex_3d.hex_0e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPshPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
variable {e e' : ℕ} {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {A : FinHolAtlas e X} {A' : FinHolAtlas e' Z}

theorem P2M_LevelTowerAlt_Comparison__holo_comp_337e2316ab0d {U : Set Z} {g : Z → ℂ} (hg : A'.HoloOn U g) {h : X → Z} (hh : HoloMap A A' h) :
    A.HoloOn (h ⁻¹' U) (g ∘ h) := by sorry

alias «LevelTowerAlt».«Comparison₂».«holo_comp» := P2M_LevelTowerAlt_Comparison__holo_comp_337e2316ab0d
