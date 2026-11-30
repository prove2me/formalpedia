-- Prove2me | Theorems.hex_70.hex_7c.Thm_GroundTheory_LocalField_FormalGroup_eq_lubinTateFormalGroup
-- name    : GroundTheory.LocalField.FormalGroup.eq_lubinTateFormalGroup
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:12:54.595654+00:00
-- url     : https://prove2.me/theorems/707c5394-9ce1-59ca-acd8-ceff4f8ce77c
-- title:
--   Formal Group: eq lubin Tate Formal Group
-- statement:
--   The Formal Group construction uses the eq lubin Tate Formal Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/LubinTateGroup.lean#L219-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/LubinTateGroup.lean#L219-L230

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

theorem GroundTheory.LocalField.FormalGroup.eq_lubinTateFormalGroup (hf : IsLubinTateSeries π f) (F : FormalGroup A) (φ : Hom F F)
    (hφ : φ.toPowerSeries = f) : F = lubinTateFormalGroup hπ hf := by sorry
