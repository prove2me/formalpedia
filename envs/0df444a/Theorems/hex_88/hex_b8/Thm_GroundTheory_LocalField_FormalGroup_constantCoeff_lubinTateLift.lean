-- Prove2me | Theorems.hex_88.hex_b8.Thm_GroundTheory_LocalField_FormalGroup_constantCoeff_lubinTateLift
-- name    : GroundTheory.LocalField.FormalGroup.constantCoeff_lubinTateLift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:47:32.071281+00:00
-- url     : https://prove2.me/theorems/88b8058d-43ad-5604-beb9-7218b53c457b
-- title:
--   Formal Group: constant Coeff lubin Tate Lift
-- statement:
--   The Formal Group construction uses the constant Coeff lubin Tate Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/LubinTate.lean#L410-L413
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/LubinTate.lean#L410-L413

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

theorem GroundTheory.LocalField.FormalGroup.constantCoeff_lubinTateLift : constantCoeff (lubinTateLift hπ hf hg a) = 0 := by sorry
