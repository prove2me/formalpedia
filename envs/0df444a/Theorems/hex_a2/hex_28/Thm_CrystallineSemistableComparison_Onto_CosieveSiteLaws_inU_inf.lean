-- Prove2me | Theorems.hex_a2.hex_28.Thm_CrystallineSemistableComparison_Onto_CosieveSiteLaws_inU_inf
-- name    : CrystallineSemistableComparison.Onto.CosieveSiteLaws.inU_inf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:46:05.888299+00:00
-- url     : https://prove2.me/theorems/a228b1ca-2690-5a9b-a17f-cfc3de141a7a
-- title:
--   Cosieve Site Laws: in U inf
-- statement:
--   The Cosieve Site Laws construction uses the in U inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/SiteLaws.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/SiteLaws.lean#L47-L49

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

theorem CrystallineSemistableComparison.Onto.CosieveSiteLaws.inU_inf (q : Z ⟶ Spec (CommRingCat.of K)) (V V' : Z.Opens) (T : Thick (smFun Z q)) :
    inU q (V ⊓ V') T ↔ inU q V T ∧ inU q V' T := by sorry
