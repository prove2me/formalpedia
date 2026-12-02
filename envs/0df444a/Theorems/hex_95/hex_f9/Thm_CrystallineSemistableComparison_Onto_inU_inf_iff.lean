-- Prove2me | Theorems.hex_95.hex_f9.Thm_CrystallineSemistableComparison_Onto_inU_inf_iff
-- name    : CrystallineSemistableComparison.Onto.inU_inf_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T11:00:46.213865+00:00
-- url     : https://prove2.me/theorems/95f9fe5d-787a-56dd-a32c-8bc2f7efe4b5
-- title:
--   Onto: in U inf iff
-- statement:
--   The Onto construction uses the in U inf iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/OptUCoverPre.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/OptUCoverPre.lean#L32-L40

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

theorem CrystallineSemistableComparison.Onto.inU_inf_iff (hSL : SiteLaws) {K : Type} [CommRing K] {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K))
    {ι : Type} (f : ι → Z.Opens) (S : Finset ι) (T : Thick (smFun Z q)) :
    inU q (S.inf f) T ↔ ∀ o ∈ S, inU q (f o) T := by sorry
