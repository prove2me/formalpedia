-- Prove2me | Theorems.hex_4a.hex_f9.Thm_GroundTheory_LocalField_FormalGroup_powerSeries_map_sigma_map_algebraMap
-- name    : GroundTheory.LocalField.FormalGroup.powerSeries_map_sigma_map_algebraMap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:48:28.978832+00:00
-- url     : https://prove2.me/theorems/4af94931-e277-5988-a44e-8ab1e750f9df
-- title:
--   Formal Group: power Series map sigma map algebra Map
-- statement:
--   The Formal Group construction uses the power Series map sigma map algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/OverUnramified.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/OverUnramified.lean#L56-L59

import Mathlib
import Definitions.hex_bf.hex_ba.Def_GroundTheory_LocalFields_FormalGroups_FrobeniusTwist
import Definitions.hex_52.hex_7c.Def_GroundTheory_LocalFields_FormalGroups_TwistedLift
import Definitions.hex_01.hex_00.Def_GroundTheory_LocalFields_FormalGroups_OverUnramified
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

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
open MvPowerSeries IsLocalRing
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (σ : B →ₐ[A] B)

theorem GroundTheory.LocalField.FormalGroup.powerSeries_map_sigma_map_algebraMap (f : PowerSeries A) :
    PowerSeries.map (σ : B →+* B) (PowerSeries.map (algebraMap A B) f) =
      PowerSeries.map (algebraMap A B) f := by sorry
