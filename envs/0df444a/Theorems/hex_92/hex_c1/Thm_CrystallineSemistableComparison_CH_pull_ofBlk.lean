-- Prove2me | Theorems.hex_92.hex_c1.Thm_CrystallineSemistableComparison_CH_pull_ofBlk
-- name    : CrystallineSemistableComparison.CH.pull_ofBlk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:53:24.134722+00:00
-- url     : https://prove2.me/theorems/92c1191b-c61d-59dc-9686-f81aec507c22
-- title:
--   CH: pull of Blk
-- statement:
--   The CH construction uses the pull of Blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/InstAddCommGroup.lean#L258-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/InstAddCommGroup.lean#L258-L259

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

theorem CrystallineSemistableComparison.CH.pull_ofBlk {F : C ⥤ ModuleCat.{0} R} {F' : C' ⥤ ModuleCat.{0} R'} (m : GlobalTheory.CatH.Mor F F' σ) (n : ℕ)
    (x : GlobalTheory.CatH.H F n) : (Mor.ofBlk m).pull n x = m.pull n x := by sorry
