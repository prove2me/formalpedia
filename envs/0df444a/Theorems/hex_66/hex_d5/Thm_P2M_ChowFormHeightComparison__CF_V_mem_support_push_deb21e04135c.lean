-- Prove2me | Theorems.hex_66.hex_d5.Thm_P2M_ChowFormHeightComparison__CF_V_mem_support_push_deb21e04135c
-- name    : P2M_ChowFormHeightComparison__CF_V_mem_support_push_deb21e04135c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:52:16.531006+00:00
-- url     : https://prove2.me/theorems/66d5cd74-6cf4-5b31-8918-553a6e4899e7
-- title:
--   P2 M Chow Form Height Comparison  CF V mem support push deb21e04135c: P2 M Chow Form Height Comparison  CF V mem support push deb21e04135c
-- statement:
--   The P2 M Chow Form Height Comparison  CF V mem support push deb21e04135c construction uses the P2 M Chow Form Height Comparison  CF V mem support push deb21e04135c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/RangeOfMemSupportPush.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/RangeOfMemSupportPush.lean#L57-L59

import Definitions.hex_d4.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntersectionNumberEqGenericRankMulProjCurve
import Definitions.hex_53.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowVanishingIdealLeAnnihilator
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_4c.hex_2e.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_RangeOfMemSupportPush
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
variable {X Y : Scheme.{0}} (i : Y ⟶ X) [IsClosedImmersion i] (G : Y.Modules)

theorem P2M_ChowFormHeightComparison__CF_V_mem_support_push_deb21e04135c (y : Y) :
    i y ∈ support ((Scheme.Modules.pushforward i).obj G) ↔ y ∈ support G := by sorry

alias «ChowFormHeightComparison₂».«CF».«V».«mem_support_push» := P2M_ChowFormHeightComparison__CF_V_mem_support_push_deb21e04135c
