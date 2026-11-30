-- Prove2me | Theorems.hex_bd.hex_60.Thm_CrystallineSemistableComparison_CH_H_eq_blk
-- name    : CrystallineSemistableComparison.CH.H_eq_blk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:53:21.193056+00:00
-- url     : https://prove2.me/theorems/bd604fc7-5f35-5bf3-8179-dab45a0d115f
-- title:
--   CH: H eq blk
-- statement:
--   The CH construction uses the H eq blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/InstAddCommGroup.lean#L256-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/InstAddCommGroup.lean#L256-L256

import Mathlib
import Definitions.hex_b3.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OfNatTrans
import Definitions.hex_1c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FaceFaceApply
import Definitions.hex_79.hex_22.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_InstAddCommGroup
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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory
open GlobalTheory.CatH (face toLast)
universe w w' w'' v u v' u' v'' u''
open CrystallineSemistableComparison
attribute [instance] Cx.instAddCommGroup Cx.instModule
universe w₁ w₂ w₃
open CrystallineSemistableComparison.CH
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R)
variable {F} {R' : Type} [CommRing R'] {C' : Type u'} [Category.{v'} C'] {F' : C' ⥤ ModuleCat.{w'} R'} {σ : R →+* R'}

theorem CrystallineSemistableComparison.CH.H_eq_blk (F : C ⥤ ModuleCat.{0} R) (n : ℕ) : H F n = GlobalTheory.CatH.H F n := by sorry
