-- Prove2me | Theorems.hex_cf.hex_55.Thm_CrystallineSemistableComparison_Onto_morU_resU
-- name    : CrystallineSemistableComparison.Onto.morU_resU
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T11:18:06.553921+00:00
-- url     : https://prove2.me/theorems/cf554e6b-2220-5682-a5a9-88cbd4715ab3
-- title:
--   Onto: mor U res U
-- statement:
--   The Onto construction uses the mor U res U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/RelInjOf.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/RelInjOf.lean#L31-L34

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

theorem CrystallineSemistableComparison.Onto.morU_resU {F : C ⥤ ModuleCat.{0} R} {F' : C' ⥤ ModuleCat.{0} R} (m : CH.Mor F F' (RingHom.id R))
    {U V : ObjectProperty C} {U' V' : ObjectProperty C'} (hV : V ≤ U) (hV' : V' ≤ U') (hU : ∀ T, U' T → U (m.G.obj T))
    (hVV : ∀ T, V' T → V (m.G.obj T)) (n : ℕ) (x : CH.Cn (U.ι ⋙ F) n) :
    (morU m hVV).pullC n ((resU F hV).pullC n x) = (resU F' hV').pullC n ((morU m hU).pullC n x) := by sorry
