-- Prove2me | Theorems.hex_63.hex_51.Thm_P2M_LevelTowerAlt_Comparison__geoFun_pts_40b19cf5128e
-- name    : P2M_LevelTowerAlt_Comparison__geoFun_pts_40b19cf5128e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:16:40.912157+00:00
-- url     : https://prove2.me/theorems/63512550-d8bf-5464-96a5-fe44c20372f3
-- title:
--   P2 M Level Tower Alt Comparison  geo Fun pts 40b19cf5128e: P2 M Level Tower Alt Comparison  geo Fun pts 40b19cf5128e
-- statement:
--   The P2 M Level Tower Alt Comparison  geo Fun pts 40b19cf5128e construction uses the P2 M Level Tower Alt Comparison  geo Fun pts 40b19cf5128e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/TendstoArFun.lean#L110-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/TendstoArFun.lean#L110-L118

import Definitions.hex_2a.hex_e4.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushTest
import Definitions.hex_a6.hex_2f.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushPF
import Definitions.hex_55.hex_9f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_GenericFibreIntersectionPullback
import Definitions.hex_43.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArithIntersectionMultilinearAllStatement
import Definitions.hex_a7.hex_22.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_MonomialLinesPermutationStatement
import Definitions.hex_d0.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HermitianCombinationSmoothConjStatement
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_01.hex_de.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_TendstoArFun
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top SheetDecomposition
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}
variable (M : RootModel Ψ N) {II : IntersectionSystem}

theorem P2M_LevelTowerAlt_Comparison__geoFun_pts_40b19cf5128e (hI : PB.Inputs) (t : ℝ) {d : ℕ} (hd : d = dimFl Ψ N) (c : Fin d → Ψ × Fin N → ℤ) :
    M.geoFun (toA (∏ j, ∑ x, c j x • X x)) * M.δ =
      ptsIntegral (e := d) M.P (fun j z => Real.log ((combLine (M.x t) (c j)).h z)) fun _ => 1 := by sorry

alias «LevelTowerAlt».«Comparison₂».«geoFun_pts» := P2M_LevelTowerAlt_Comparison__geoFun_pts_40b19cf5128e
