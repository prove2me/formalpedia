-- Prove2me | Theorems.hex_62.hex_4b.Thm_GroundTheory_LocalField_FormalGroup_linearCoeff_apply
-- name    : GroundTheory.LocalField.FormalGroup.linearCoeff_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:48:09.588051+00:00
-- url     : https://prove2.me/theorems/624b10ec-ce09-5237-a596-07b7c739a00f
-- title:
--   Formal Group: linear Coeff apply
-- statement:
--   The Formal Group construction uses the linear Coeff apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/Basics.lean#L420-L421
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/Basics.lean#L420-L421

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

theorem GroundTheory.LocalField.FormalGroup.linearCoeff_apply [F.IsComm] (f : Hom F F) :
    linearCoeff F f = PowerSeries.coeff 1 f.toPowerSeries := by sorry
