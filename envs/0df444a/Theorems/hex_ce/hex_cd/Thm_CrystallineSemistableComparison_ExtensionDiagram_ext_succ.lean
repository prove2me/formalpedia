-- Prove2me | Theorems.hex_ce.hex_cd.Thm_CrystallineSemistableComparison_ExtensionDiagram_ext_succ
-- name    : CrystallineSemistableComparison.ExtensionDiagram.ext_succ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:45:21.293235+00:00
-- url     : https://prove2.me/theorems/cecd0c4b-7ced-5878-ac14-67efd4a5ebb7
-- title:
--   Extension Diagram: ext succ
-- statement:
--   The Extension Diagram construction uses the ext succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/CechDesc.lean#L79-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/CechDesc.lean#L79-L91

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
variable {E' E : C ⥤ Type t} (p : E' ⟶ E) (hp : ∀ T, Function.Surjective (p.app T))
variable (F : C ⥤ ModuleCat.{w} R)

theorem CrystallineSemistableComparison.ExtensionDiagram.ext_succ {q n : ℕ} (f : Cn (elF (cech p (n + 1)) F) q) (s : ComposableArrows (cech p (n + 1)).Elements q) (i : Fin (n + 2)) :
    @Eq (F.obj (s.obj (Fin.last q)).1) (f (ext p hp s ⋙ CategoryOfElements.map (cechMap p i.succ.succAbove)))
      (f (ext p hp (s ⋙ CategoryOfElements.map (cechMap p i.succAbove)))) := by sorry
