-- Prove2me | Theorems.hex_58.hex_8a.Thm_GroundTheory_Arith_Abelian_map_addIntercept
-- name    : GroundTheory.Arith.Abelian.map_addIntercept
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:49:33.647066+00:00
-- url     : https://prove2.me/theorems/588a4266-9aab-53ae-87bc-10666eb06a4a
-- title:
--   Abelian: map add Intercept
-- statement:
--   The Abelian construction uses the map add Intercept property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L261-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L261-L263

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

theorem GroundTheory.Arith.Abelian.map_addIntercept : MvPowerSeries.map f (addIntercept W) = addIntercept (W.map f) := by sorry
