-- Prove2me | Theorems.hex_bd.hex_90.Thm_P2M_LevelTowerAlt_Comparison__arFun_prod_83335c5a3f09
-- name    : P2M_LevelTowerAlt_Comparison__arFun_prod_83335c5a3f09
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:16:09.310667+00:00
-- url     : https://prove2.me/theorems/bd901221-3109-567a-9c23-f4d139a31663
-- title:
--   P2 M Level Tower Alt Comparison  ar Fun prod 83335c5a3f09: P2 M Level Tower Alt Comparison  ar Fun prod 83335c5a3f09
-- statement:
--   The P2 M Level Tower Alt Comparison  ar Fun prod 83335c5a3f09 construction uses the P2 M Level Tower Alt Comparison  ar Fun prod 83335c5a3f09 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/TendstoArFun.lean#L96-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/TendstoArFun.lean#L96-L108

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

theorem P2M_LevelTowerAlt_Comparison__arFun_prod_83335c5a3f09 (hII : IsFullIntersectionSystem II) (t : ℝ) {d : ℕ} (hd : d = dimFl Ψ N + 1) (c : Fin d → Ψ × Fin N → ℤ) :
    M.arFun II t (toA (∏ j, ∑ x, c j x • X x)) * M.δ = II M.K M.ι M.P d fun j => combLine (M.x t) (c j) := by sorry

alias «LevelTowerAlt».«Comparison₂».«arFun_prod» := P2M_LevelTowerAlt_Comparison__arFun_prod_83335c5a3f09
