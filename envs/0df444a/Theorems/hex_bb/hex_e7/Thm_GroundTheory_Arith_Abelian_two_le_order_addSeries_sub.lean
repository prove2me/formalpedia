-- Prove2me | Theorems.hex_bb.hex_e7.Thm_GroundTheory_Arith_Abelian_two_le_order_addSeries_sub
-- name    : GroundTheory.Arith.Abelian.two_le_order_addSeries_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:41:56.184915+00:00
-- url     : https://prove2.me/theorems/bbe7ef7c-4d53-5cba-8ebc-a919e68981a1
-- title:
--   Abelian: two le order add Series sub
-- statement:
--   The Abelian construction uses the two le order add Series sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L357-L371
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L357-L371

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
variable {τ : Type*}

theorem GroundTheory.Arith.Abelian.two_le_order_addSeries_sub :
    (2 : ℕ∞) ≤ MvPowerSeries.order (addSeries W - (MvPowerSeries.X 0 + MvPowerSeries.X 1)) := by sorry
