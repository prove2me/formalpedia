-- Prove2me | Theorems.hex_c4.hex_9b.Thm_GroundTheory_LocalField_FormalGroup_lubinTateHom_self_uniformizer
-- name    : GroundTheory.LocalField.FormalGroup.lubinTateHom_self_uniformizer
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:13:09.549389+00:00
-- url     : https://prove2.me/theorems/c49bb937-41f3-5bc7-8f79-6ab174b695fc
-- title:
--   Formal Group: lubin Tate Hom self uniformizer
-- statement:
--   The Formal Group construction uses the lubin Tate Hom self uniformizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/LubinTateGroup.lean#L358-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/LubinTateGroup.lean#L358-L360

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

theorem GroundTheory.LocalField.FormalGroup.lubinTateHom_self_uniformizer :
    (lubinTateHom hπ hf hf π).toPowerSeries = f := by sorry
