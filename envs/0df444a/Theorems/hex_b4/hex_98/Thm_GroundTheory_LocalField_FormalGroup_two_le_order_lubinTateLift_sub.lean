-- Prove2me | Theorems.hex_b4.hex_98.Thm_GroundTheory_LocalField_FormalGroup_two_le_order_lubinTateLift_sub
-- name    : GroundTheory.LocalField.FormalGroup.two_le_order_lubinTateLift_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:53:27.507297+00:00
-- url     : https://prove2.me/theorems/b498f81f-afc1-569a-9153-019b0139c9e1
-- title:
--   Formal Group: two le order lubin Tate Lift sub
-- statement:
--   The Formal Group construction uses the two le order lubin Tate Lift sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/LubinTate.lean#L396-L398
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/LubinTate.lean#L396-L398

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_32.hex_9e.Def_GroundTheory_LocalFields_FormalGroups_LubinTate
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
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {π : A}
variable [Finite (IsLocalRing.ResidueField A)] (hπ : Irreducible π) {f g : PowerSeries A}
include hπ
variable {σ : Type*} [Fintype σ] (hf : IsLubinTateSeries π f) (hg : IsLubinTateSeries π g)
  (a : σ → A)

theorem GroundTheory.LocalField.FormalGroup.two_le_order_lubinTateLift_sub :
    (2 : ℕ∞) ≤ order (lubinTateLift hπ hf hg a - sum₂ a) := by sorry
