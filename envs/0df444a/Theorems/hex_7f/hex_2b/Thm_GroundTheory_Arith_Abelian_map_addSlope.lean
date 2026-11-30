-- Prove2me | Theorems.hex_7f.hex_2b.Thm_GroundTheory_Arith_Abelian_map_addSlope
-- name    : GroundTheory.Arith.Abelian.map_addSlope
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:16:15.16641+00:00
-- url     : https://prove2.me/theorems/7f2b7fea-ed01-555e-84ce-282003c2dc35
-- title:
--   Abelian: map add Slope
-- statement:
--   The Abelian construction uses the map add Slope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L258-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L258-L259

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
variable {S : Type*} [CommRing S] (f : R →+* S)

theorem GroundTheory.Arith.Abelian.map_addSlope : MvPowerSeries.map f (addSlope W) = addSlope (W.map f) := by sorry
