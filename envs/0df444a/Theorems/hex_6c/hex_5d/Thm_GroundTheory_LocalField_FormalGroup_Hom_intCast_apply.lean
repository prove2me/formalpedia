-- Prove2me | Theorems.hex_6c.hex_5d.Thm_GroundTheory_LocalField_FormalGroup_Hom_intCast_apply
-- name    : GroundTheory.LocalField.FormalGroup.Hom.intCast_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:48:16.865659+00:00
-- url     : https://prove2.me/theorems/6c5da0d6-02ae-4e57-a6f6-feb381263597
-- title:
--   Hom: int Cast apply
-- statement:
--   The Hom construction uses the int Cast apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/Basics.lean#L343-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/Basics.lean#L343-L349

import Mathlib
import Definitions.hex_e0.hex_ce.Def_GroundTheory_LocalFields_FormalGroups_Inverse
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open MvPowerSeries
variable {R : Type*} [CommRing R]
variable {F G H : FormalGroup R}
open GroundTheory.LocalField.FormalGroup.Hom
variable [F.IsComm]

theorem GroundTheory.LocalField.FormalGroup.Hom.intCast_apply (n : ℤ) {σ : Type*} (x : F.Point σ) : (n : Hom F F).apply x = n • x := by sorry
