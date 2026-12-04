-- Prove2me | Theorems.hex_d7.hex_f6.Thm_CrystallineSemistableComparison_Onto_IsoBijectionLift_inU_mono
-- name    : CrystallineSemistableComparison.Onto.IsoBijectionLift.inU_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:01:52.643654+00:00
-- url     : https://prove2.me/theorems/d7f66c21-8849-5a32-ba19-4c08e002d591
-- title:
--   Iso Bijection Lift: in U mono
-- statement:
--   The Iso Bijection Lift construction uses the in U mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/IsoBij.lean#L104-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/IsoBij.lean#L104-L105

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_b3.hex_40.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_AffRelOf
import Definitions.hex_2b.hex_88.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_SiteLaws
import Definitions.hex_18.hex_25.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_IsoBij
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
universe w w'
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open CrystallineSemistableComparison.Onto.IsoBijectionLift
variable {K : Type} [CommRing K] {Z Y : Scheme.{0}}
variable (π : Y ⟶ Z) (U : Z.Opens) [IsIso (π ∣_ U)]
variable (q : Z ⟶ Spec (CommRingCat.of K))

theorem CrystallineSemistableComparison.Onto.IsoBijectionLift.inU_mono {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of K)) {V V' : X.Opens} (h : V ≤ V')
    (T : Thick (smFun X p)) : inU p V T → inU p V' T := by sorry
