-- Prove2me | Theorems.hex_d4.hex_c5.Thm_CrystallineSemistableComparison_Onto_resU_restrict
-- name    : CrystallineSemistableComparison.Onto.resU_restrict
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T11:18:07.81413+00:00
-- url     : https://prove2.me/theorems/d4c519c5-4538-5fb3-abe9-ab7119f49073
-- title:
--   Onto: res U restrict
-- statement:
--   The Onto construction uses the res U restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/RelInjOf.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/RelInjOf.lean#L40-L41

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

theorem CrystallineSemistableComparison.Onto.resU_restrict (F : C ⥤ ModuleCat.{0} R) {U V : ObjectProperty C} (h : V ≤ U) (n : ℕ) (z : CH.Cn F n) :
    (resU F h).pullC n ((CH.Mor.restrict F U.ι).pullC n z) = (CH.Mor.restrict F V.ι).pullC n z := by sorry
