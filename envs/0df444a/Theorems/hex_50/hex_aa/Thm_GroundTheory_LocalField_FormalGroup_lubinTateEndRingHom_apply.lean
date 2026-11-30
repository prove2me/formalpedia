-- Prove2me | Theorems.hex_50.hex_aa.Thm_GroundTheory_LocalField_FormalGroup_lubinTateEndRingHom_apply
-- name    : GroundTheory.LocalField.FormalGroup.lubinTateEndRingHom_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:17:40.027617+00:00
-- url     : https://prove2.me/theorems/50aa1244-60c6-5acb-99c5-27db89cf66bc
-- title:
--   Formal Group: lubin Tate End Ring Hom apply
-- statement:
--   The Formal Group construction uses the lubin Tate End Ring Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/LubinTateGroup.lean#L385-L386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/LubinTateGroup.lean#L385-L386

import Mathlib
import Definitions.hex_32.hex_9e.Def_GroundTheory_LocalFields_FormalGroups_LubinTate
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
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
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Finite (IsLocalRing.ResidueField A)] {π : A} (hπ : Irreducible π) {f g h : PowerSeries A}
include hπ
variable (hf : IsLubinTateSeries π f) (hg : IsLubinTateSeries π g) (hh : IsLubinTateSeries π h)

theorem GroundTheory.LocalField.FormalGroup.lubinTateEndRingHom_apply (a : A) : lubinTateEndRingHom hπ hf a = lubinTateHom hπ hf hf a := by sorry
