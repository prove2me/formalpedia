-- Prove2me | Theorems.hex_c0.hex_41.Thm_CrystallineSemistableComparison_Onto_CosieveSiteLaws_pt_G
-- name    : CrystallineSemistableComparison.Onto.CosieveSiteLaws.pt_G
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:45:19.576292+00:00
-- url     : https://prove2.me/theorems/c04112af-8a92-5906-b415-38ceb8ce7c0f
-- title:
--   Cosieve Site Laws: pt G
-- statement:
--   The Cosieve Site Laws construction uses the pt G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/SiteLaws.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/SiteLaws.lean#L51-L52

import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_2b.hex_88.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_SiteLaws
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
open CrystallineSemistableComparison.Onto.CosieveSiteLaws
variable {K : Type} [CommRing K] {W Z Y : Scheme.{0}}

theorem CrystallineSemistableComparison.Onto.CosieveSiteLaws.pt_G (q : Z ⟶ Spec (CommRingCat.of K)) (u : Y ⟶ Z) (T : Thick (smFun Y (u ≫ q))) :
    ptZ q ((smS u rfl).G.obj T) = ptZ (u ≫ q) T ≫ u := by sorry
