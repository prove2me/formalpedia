-- Prove2me | Theorems.hex_72.hex_aa.Thm_CrystallineSemistableComparison_Onto_capU_pre
-- name    : CrystallineSemistableComparison.Onto.capU_pre
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T11:01:01.103158+00:00
-- url     : https://prove2.me/theorems/72aa00d5-0128-528a-aad1-c8768199fc32
-- title:
--   Onto: cap U pre
-- statement:
--   The Onto construction uses the cap U pre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/OptUCoverPre.lean#L54-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/OptUCoverPre.lean#L54-L62

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_4d.hex_ad.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_OptUCoverPre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT

theorem CrystallineSemistableComparison.Onto.capU_pre (hSL : SiteLaws) {K : Type} [CommRing K] {Z Y : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K))
    (π : Y ⟶ Z) {ι : Type} [DecidableEq ι] (f : ι → Z.Opens) (S : Finset ι) (hS : S.Nonempty) :
    capU (fun o => inU (π ≫ q) (π ⁻¹ᵁ f o)) S = inU (π ≫ q) (π ⁻¹ᵁ S.inf f) := by sorry
