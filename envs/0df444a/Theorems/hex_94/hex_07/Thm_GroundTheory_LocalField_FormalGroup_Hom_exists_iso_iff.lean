-- Prove2me | Theorems.hex_94.hex_07.Thm_GroundTheory_LocalField_FormalGroup_Hom_exists_iso_iff
-- name    : GroundTheory.LocalField.FormalGroup.Hom.exists_iso_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:18:42.254283+00:00
-- url     : https://prove2.me/theorems/94071605-be1e-5f3c-b410-c122958c9155
-- title:
--   Hom: exists iso iff
-- statement:
--   The Hom construction uses the exists iso iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/Basics.lean#L484-L486
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/Basics.lean#L484-L486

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

theorem GroundTheory.LocalField.FormalGroup.Hom.exists_iso_iff (f : Hom F G) :
    (∃ e : Iso F G, e.hom = f) ↔ IsUnit (PowerSeries.coeff 1 f.toPowerSeries) := by sorry
