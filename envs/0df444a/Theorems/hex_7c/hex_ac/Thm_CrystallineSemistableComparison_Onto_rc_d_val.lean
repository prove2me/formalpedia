-- Prove2me | Theorems.hex_7c.hex_ac.Thm_CrystallineSemistableComparison_Onto_rc_d_val
-- name    : CrystallineSemistableComparison.Onto.rc_d_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T11:18:07.087586+00:00
-- url     : https://prove2.me/theorems/7cac56e6-c79a-5c81-a113-2ba09e331cca
-- title:
--   Onto: rc d val
-- statement:
--   The Onto construction uses the rc d val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/RelInjOf.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/RelInjOf.lean#L28-L29

import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_4d.hex_ad.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_OptUCoverPre
import Definitions.hex_ae.hex_ad.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_RelInjOf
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
universe u v u' v'
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']

theorem CrystallineSemistableComparison.Onto.rc_d_val (F : C ⥤ ModuleCat.{0} R) (U : ObjectProperty C) {Q : ObjectProperty C} (hQ : Cosieve Q) (n : ℕ)
    (y : (RC F U hQ).X n) : ((RC F U hQ).d n y).1 = CH.d (U.ι ⋙ F) n y.1 := by sorry
