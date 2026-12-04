-- Prove2me | Theorems.hex_7a.hex_c5.Thm_CrystallineSemistableComparison_Onto_resU_bij_of_le
-- name    : CrystallineSemistableComparison.Onto.resU_bij_of_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:20:30.434863+00:00
-- url     : https://prove2.me/theorems/7ac54ade-52fe-5f46-a8d2-7f8c3f4561a6
-- title:
--   Onto: res U bij of le
-- statement:
--   The Onto construction uses the res U bij of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/ZarAbs.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/ZarAbs.lean#L33-L37

import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_a0.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_ZarAbs
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull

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
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
universe w u v
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R)

theorem CrystallineSemistableComparison.Onto.resU_bij_of_le {P P' : ObjectProperty C} (h : P' ≤ P) (h' : P ≤ P') (n : ℕ) :
    Function.Bijective ((resU F h).pull n) := by sorry
