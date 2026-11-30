-- Prove2me | Theorems.hex_a2.hex_55.Thm_P2M_LevelTowerAlt_Comparison__holo_mono_dc33cf43fdf5
-- name    : P2M_LevelTowerAlt_Comparison__holo_mono_dc33cf43fdf5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:46:25.419016+00:00
-- url     : https://prove2.me/theorems/a255ba89-7097-5a7b-8032-1150087f8d4b
-- title:
--   P2 M Level Tower Alt Comparison  holo mono dc33cf43fdf5: P2 M Level Tower Alt Comparison  holo mono dc33cf43fdf5
-- statement:
--   The P2 M Level Tower Alt Comparison  holo mono dc33cf43fdf5 construction uses the P2 M Level Tower Alt Comparison  holo mono dc33cf43fdf5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsPshPull.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsPshPull.lean#L17-L18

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

theorem P2M_LevelTowerAlt_Comparison__holo_mono_dc33cf43fdf5 {U V : Set X} {g : X → ℂ} (h : A.HoloOn U g) (hVU : V ⊆ U) : A.HoloOn V g := by sorry

alias «LevelTowerAlt».«Comparison₂».«holo_mono» := P2M_LevelTowerAlt_Comparison__holo_mono_dc33cf43fdf5
