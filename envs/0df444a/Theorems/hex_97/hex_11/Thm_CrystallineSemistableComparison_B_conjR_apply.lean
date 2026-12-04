-- Prove2me | Theorems.hex_97.hex_11.Thm_CrystallineSemistableComparison_B_conjR_apply
-- name    : CrystallineSemistableComparison.B.conjR_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:59:42.126608+00:00
-- url     : https://prove2.me/theorems/9711a281-0ea7-5dc2-898c-5cb33c192e82
-- title:
--   B: conj R apply
-- statement:
--   The B construction uses the conj R apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/FCechLoc.lean#L323-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/FCechLoc.lean#L323-L326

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

theorem CrystallineSemistableComparison.B.conjR_apply {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R) {X Y : C} (h : X = Y)
    (ρ : A →+* Module.End R (F.obj Y)) (a : A) (x : F.obj X) :
    conjR F h ρ a x = (F.map (eqToHom h.symm)).hom (ρ a ((F.map (eqToHom h)).hom x)) := by sorry
