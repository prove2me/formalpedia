-- Prove2me | Theorems.hex_80.hex_b8.Thm_GroundTheory_Arith_Abelian_map_invOfUnit_one
-- name    : GroundTheory.Arith.Abelian.map_invOfUnit_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:16:12.931987+00:00
-- url     : https://prove2.me/theorems/80b85fa6-7f3f-5506-a9a1-ad68a473a640
-- title:
--   Abelian: map inv Of Unit one
-- statement:
--   The Abelian construction uses the map inv Of Unit one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L170-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L170-L181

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

theorem GroundTheory.Arith.Abelian.map_invOfUnit_one {σ : Type*} {S : Type*} [CommRing S] (f : R →+* S)
    {φ : MvPowerSeries σ R} (h : MvPowerSeries.constantCoeff φ = 1) :
    MvPowerSeries.map f (MvPowerSeries.invOfUnit φ 1) =
      MvPowerSeries.invOfUnit (MvPowerSeries.map f φ) 1 := by sorry
