-- Prove2me | Theorems.hex_a7.hex_f9.Thm_GroundTheory_LocalField_FormalGroup_Hom_one_apply
-- name    : GroundTheory.LocalField.FormalGroup.Hom.one_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:23:03.135034+00:00
-- url     : https://prove2.me/theorems/a7f9b4ea-44e9-5757-9495-e6a2b12fe6d0
-- title:
--   Hom: one apply
-- statement:
--   The Hom construction uses the one apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/Basics.lean#L340-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/Basics.lean#L340-L341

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

theorem GroundTheory.LocalField.FormalGroup.Hom.one_apply {σ : Type*} (x : F.Point σ) : (1 : Hom F F).apply x = x := by sorry
