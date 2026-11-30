-- Prove2me | Theorems.hex_d7.hex_a7.Thm_CrystallineSemistableComparison_ExtensionDiagram_dh_apply
-- name    : CrystallineSemistableComparison.ExtensionDiagram.dh_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:45:30.990482+00:00
-- url     : https://prove2.me/theorems/d7a7c10f-e5fe-4312-9d4c-7c6332edd40e
-- title:
--   Extension Diagram: dh apply
-- statement:
--   The Extension Diagram construction uses the dh apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/CechDesc.lean#L68-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/CechDesc.lean#L68-L73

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

theorem CrystallineSemistableComparison.ExtensionDiagram.dh_apply {q n : ℕ} (f : Cn (elF (cech p n) F) q) (s : ComposableArrows (cech p (n + 1)).Elements q) :
    @Eq (F.obj (s.obj (Fin.last q)).1) ((cechCos p F).dcx.dh n q f s)
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • f (s ⋙ CategoryOfElements.map (cechMap p i.succAbove))) := by sorry
