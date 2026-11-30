-- Prove2me | Theorems.hex_c5.hex_2b.Thm_P2M_LevelTowerAlt_Comparison__LocRe_comp_90ea750aef87
-- name    : P2M_LevelTowerAlt_Comparison__LocRe_comp_90ea750aef87
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:23:59.118132+00:00
-- url     : https://prove2.me/theorems/c52bc525-bf96-5fa7-baf3-a56f378a2506
-- title:
--   P2 M Level Tower Alt Comparison  Loc Re comp 90ea750aef87: P2 M Level Tower Alt Comparison  Loc Re comp 90ea750aef87
-- statement:
--   The P2 M Level Tower Alt Comparison  Loc Re comp 90ea750aef87 construction uses the P2 M Level Tower Alt Comparison  Loc Re comp 90ea750aef87 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsPshPull.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsPshPull.lean#L69-L71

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

theorem P2M_LevelTowerAlt_Comparison__LocRe_comp_90ea750aef87 {u : Z → ℝ} {h : X → Z} (hh : HoloMap A A' h) {x : X} (hu : LocRe A' u (h x)) : LocRe A (fun y => u (h y)) x := by sorry

alias «LevelTowerAlt».«Comparison₂».«LocRe».«comp» := P2M_LevelTowerAlt_Comparison__LocRe_comp_90ea750aef87
