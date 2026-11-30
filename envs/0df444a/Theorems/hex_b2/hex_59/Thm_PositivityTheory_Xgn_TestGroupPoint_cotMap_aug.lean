-- Prove2me | Theorems.hex_b2.hex_59.Thm_PositivityTheory_Xgn_TestGroupPoint_cotMap_aug
-- name    : PositivityTheory.Xgn.TestGroupPoint.cotMap_aug
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:31:40.483123+00:00
-- url     : https://prove2.me/theorems/b25993f9-fe36-40cb-b404-6b1a4acd8941
-- title:
--   Test Group Point: cot Map aug
-- statement:
--   The Test Group Point construction uses the cot Map aug property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsDerGen.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsDerGen.lean#L45-L48

import Mathlib
import Definitions.hex_6a.hex_20.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValAtSpecMap
import Definitions.hex_a3.hex_94.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsDerGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint

theorem PositivityTheory.Xgn.TestGroupPoint.cotMap_aug {R T : Type} [CommRing R] [CommGroup T] (A : Subalgebra R (T → R)) (a : augIdeal A) :
    cotMap A a.1 = (augIdeal A).toCotangent a := by sorry
