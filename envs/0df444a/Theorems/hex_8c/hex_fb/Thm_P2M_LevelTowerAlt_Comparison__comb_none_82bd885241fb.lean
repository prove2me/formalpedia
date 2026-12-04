-- Prove2me | Theorems.hex_8c.hex_fb.Thm_P2M_LevelTowerAlt_Comparison__comb_none_82bd885241fb
-- name    : P2M_LevelTowerAlt_Comparison__comb_none_82bd885241fb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:16:09.661911+00:00
-- url     : https://prove2.me/theorems/8cfb6dd9-4824-50bd-93da-c7c857372d5c
-- title:
--   P2 M Level Tower Alt Comparison  comb none 82bd885241fb: P2 M Level Tower Alt Comparison  comb none 82bd885241fb
-- statement:
--   The P2 M Level Tower Alt Comparison  comb none 82bd885241fb construction uses the P2 M Level Tower Alt Comparison  comb none 82bd885241fb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/TendstoArFun.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/TendstoArFun.lean#L30-L32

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
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]

theorem P2M_LevelTowerAlt_Comparison__comb_none_82bd885241fb {σ : Type} [Fintype σ] (c₀ : HermLine J) (l : σ → HermLine J) :
    combLine (fun o : Option σ => o.elim c₀ l) (fun o => o.elim 1 0) = c₀ := by sorry

alias «LevelTowerAlt».«Comparison₂».«comb_none» := P2M_LevelTowerAlt_Comparison__comb_none_82bd885241fb
