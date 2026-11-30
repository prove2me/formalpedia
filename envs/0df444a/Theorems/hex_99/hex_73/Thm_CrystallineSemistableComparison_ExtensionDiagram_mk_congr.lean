-- Prove2me | Theorems.hex_99.hex_73.Thm_CrystallineSemistableComparison_ExtensionDiagram_mk_congr
-- name    : CrystallineSemistableComparison.ExtensionDiagram.mk_congr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:45:20.265401+00:00
-- url     : https://prove2.me/theorems/9973a2d9-0de6-58e0-922a-39fb8f6cdc93
-- title:
--   Extension Diagram: mk congr
-- statement:
--   The Extension Diagram construction uses the mk congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/CechDesc.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/CechDesc.lean#L19-L22

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_ba.hex_a0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechDesc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.ExtensionDiagram
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]

theorem CrystallineSemistableComparison.ExtensionDiagram.mk_congr {Y : C ⥤ Type t} (F : C ⥤ ModuleCat.{w} R) {q : ℕ} (f : Cn (elF Y F) q) (c : ComposableArrows C q)
    {y y' : ∀ k, Y.obj (c.obj k)} h h' (e : y = y') :
    @Eq (F.obj (c.obj (Fin.last q))) (f (mk c y h)) (f (mk c y' h')) := by sorry
