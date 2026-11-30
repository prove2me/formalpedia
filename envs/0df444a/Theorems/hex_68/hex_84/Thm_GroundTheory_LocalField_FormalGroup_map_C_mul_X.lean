-- Prove2me | Theorems.hex_68.hex_84.Thm_GroundTheory_LocalField_FormalGroup_map_C_mul_X
-- name    : GroundTheory.LocalField.FormalGroup.map_C_mul_X
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:49:25.095606+00:00
-- url     : https://prove2.me/theorems/68846f77-a12a-4745-86a3-aaf9730869d2
-- title:
--   Formal Group: map C mul X
-- statement:
--   The Formal Group construction uses the map C mul X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/OverUnramified.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/OverUnramified.lean#L61-L65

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

theorem GroundTheory.LocalField.FormalGroup.map_C_mul_X {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : R) :
    MvPowerSeries.map φ (PowerSeries.C a * PowerSeries.X : PowerSeries R) =
      PowerSeries.C (φ a) * PowerSeries.X := by sorry
