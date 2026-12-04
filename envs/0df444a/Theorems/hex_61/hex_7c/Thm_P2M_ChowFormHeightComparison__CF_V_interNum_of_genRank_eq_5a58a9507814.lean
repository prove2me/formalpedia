-- Prove2me | Theorems.hex_61.hex_7c.Thm_P2M_ChowFormHeightComparison__CF_V_interNum_of_genRank_eq_5a58a9507814
-- name    : P2M_ChowFormHeightComparison__CF_V_interNum_of_genRank_eq_5a58a9507814
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:52:06.640031+00:00
-- url     : https://prove2.me/theorems/617c83d7-f4bb-5163-94e6-1c9417f842aa
-- title:
--   P2 M Chow Form Height Comparison  CF V inter Num of gen Rank eq 5a58a9507814: P2 M Chow Form Height Comparison  CF V inter Num of gen Rank eq 5a58a9507814
-- statement:
--   The P2 M Chow Form Height Comparison  CF V inter Num of gen Rank eq 5a58a9507814 construction uses the P2 M Chow Form Height Comparison  CF V inter Num of gen Rank eq 5a58a9507814 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/RangeOfMemSupportPush.lean#L75-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/RangeOfMemSupportPush.lean#L75-L115

import Definitions.hex_d4.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntersectionNumberEqGenericRankMulProjCurve
import Definitions.hex_53.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowVanishingIdealLeAnnihilator
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_4c.hex_2e.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_RangeOfMemSupportPush
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechPic GlobalTheory.QCoh GlobalTheory.VB
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.V
variable {κ : Type} [Field κ]

theorem P2M_ChowFormHeightComparison__CF_V_interNum_of_genRank_eq_5a58a9507814 {Z : Scheme.{0}} [IsIntegral Z] [Algebra κ Γ(Z, ⊤)] (hp : IsProjOver (strHom κ Z))
    {d : ℕ} (hd : topologicalKrullDim Z ≤ d) {P : Fin d → LB Z} (hL : ∀ j, (P j).IsLB) (r : ℕ) :
    ∀ (G : Z.Modules) [QCoh.IsFiniteQC G], genRank G = r →
      interNum κ G P = r * interNum κ (GlobalTheory.structureModule Z) P := by sorry

alias «ChowFormHeightComparison₂».«CF».«V».«interNum_of_genRank_eq» := P2M_ChowFormHeightComparison__CF_V_interNum_of_genRank_eq_5a58a9507814
