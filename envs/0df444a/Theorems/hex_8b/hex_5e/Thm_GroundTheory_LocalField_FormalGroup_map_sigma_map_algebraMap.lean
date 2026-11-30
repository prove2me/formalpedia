-- Prove2me | Theorems.hex_8b.hex_5e.Thm_GroundTheory_LocalField_FormalGroup_map_sigma_map_algebraMap
-- name    : GroundTheory.LocalField.FormalGroup.map_sigma_map_algebraMap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:48:13.636211+00:00
-- url     : https://prove2.me/theorems/8b5e6f5b-d3e1-5219-b31b-03a1875fc8a7
-- title:
--   Formal Group: map sigma map algebra Map
-- statement:
--   The Formal Group construction uses the map sigma map algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/OverUnramified.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/OverUnramified.lean#L50-L54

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

theorem GroundTheory.LocalField.FormalGroup.map_sigma_map_algebraMap {ι : Type*} (Φ : MvPowerSeries ι A) :
    MvPowerSeries.map (σ : B →+* B) (MvPowerSeries.map (algebraMap A B) Φ) =
      MvPowerSeries.map (algebraMap A B) Φ := by sorry
