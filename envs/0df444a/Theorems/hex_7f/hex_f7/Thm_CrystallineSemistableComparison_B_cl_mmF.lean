-- Prove2me | Theorems.hex_7f.hex_f7.Thm_CrystallineSemistableComparison_B_cl_mmF
-- name    : CrystallineSemistableComparison.B.cl_mmF
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:59:41.336064+00:00
-- url     : https://prove2.me/theorems/7ff774c6-45a7-596c-8847-1ba58cd6d0f1
-- title:
--   B: cl mm F
-- statement:
--   The B construction uses the cl mm F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/FCechLoc.lean#L333-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/FCechLoc.lean#L333-L335

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_19.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FCechLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.B
variable {R : Type} [CommRing R] {A : Type} [CommRing A]

theorem CrystallineSemistableComparison.B.cl_mmF {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : F.obj X) : (F.map g).hom ((F.map f).hom x) = (F.map (f ≫ g)).hom x := by sorry
