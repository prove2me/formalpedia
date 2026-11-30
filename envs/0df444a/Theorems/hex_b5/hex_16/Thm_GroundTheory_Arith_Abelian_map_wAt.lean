-- Prove2me | Theorems.hex_b5.hex_16.Thm_GroundTheory_Arith_Abelian_map_wAt
-- name    : GroundTheory.Arith.Abelian.map_wAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:41:57.012624+00:00
-- url     : https://prove2.me/theorems/b516ec67-074a-5f5a-8377-35fdbb96e786
-- title:
--   Abelian: map w At
-- statement:
--   The Abelian construction uses the map w At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L199-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L199-L202

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

theorem GroundTheory.Arith.Abelian.map_wAt {τ : Type*} {S : Type*} [CommRing S] (f : R →+* S) {u : MvPowerSeries τ R}
    (hu : MvPowerSeries.constantCoeff u = 0) :
    MvPowerSeries.map f (wAt W u) = wAt (W.map f) (MvPowerSeries.map f u) := by sorry
