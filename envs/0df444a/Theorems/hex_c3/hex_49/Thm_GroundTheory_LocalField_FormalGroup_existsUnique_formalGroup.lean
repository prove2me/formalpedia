-- Prove2me | Theorems.hex_c3.hex_49.Thm_GroundTheory_LocalField_FormalGroup_existsUnique_formalGroup
-- name    : GroundTheory.LocalField.FormalGroup.existsUnique_formalGroup
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:17:36.503883+00:00
-- url     : https://prove2.me/theorems/c3498e8b-8084-5aae-8383-6efa463b3734
-- title:
--   Formal Group: exists Unique formal Group
-- statement:
--   The Formal Group construction uses the exists Unique formal Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/LubinTateGroup.lean#L232-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/LubinTateGroup.lean#L232-L235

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
  [Finite (IsLocalRing.ResidueField A)] {π : A} {f g h : PowerSeries A}
variable (hπ : Irreducible π)
include hπ

theorem GroundTheory.LocalField.FormalGroup.existsUnique_formalGroup (hf : IsLubinTateSeries π f) :
    ∃! F : FormalGroup A, ∃ φ : Hom F F, φ.toPowerSeries = f := by sorry
