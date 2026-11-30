-- Prove2me | Theorems.hex_d7.hex_ea.Thm_GroundTheory_LocalField_FormalGroup_Hom_one_def
-- name    : GroundTheory.LocalField.FormalGroup.Hom.one_def
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:48:28.897247+00:00
-- url     : https://prove2.me/theorems/d7ea26fd-1fe8-483b-8333-cbe92546dabd
-- title:
--   Hom: one def
-- statement:
--   The Hom construction uses the one def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/Basics.lean#L217-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/Basics.lean#L217-L217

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

theorem GroundTheory.LocalField.FormalGroup.Hom.one_def : (1 : Hom F F) = id F := by sorry
