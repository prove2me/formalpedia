-- Prove2me | Theorems.hex_86.hex_b8.Thm_GroundTheory_LocalField_FormalGroup_Hom_toPowerSeries_add
-- name    : GroundTheory.LocalField.FormalGroup.Hom.toPowerSeries_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:52:40.9801+00:00
-- url     : https://prove2.me/theorems/86b80429-c6b3-5707-a3a9-503ed2acb2af
-- title:
--   Hom: to Power Series add
-- statement:
--   The Hom construction uses the to Power Series add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/Basics.lean#L269-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/Basics.lean#L269-L270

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
variable [G.IsComm]

theorem GroundTheory.LocalField.FormalGroup.Hom.toPowerSeries_add (f g : Hom F G) :
    (f + g).toPowerSeries = subst ![f.toPowerSeries, g.toPowerSeries] G.toPowerSeries := by sorry
