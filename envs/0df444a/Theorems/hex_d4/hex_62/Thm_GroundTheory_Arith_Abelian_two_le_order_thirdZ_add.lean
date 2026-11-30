-- Prove2me | Theorems.hex_d4.hex_62.Thm_GroundTheory_Arith_Abelian_two_le_order_thirdZ_add
-- name    : GroundTheory.Arith.Abelian.two_le_order_thirdZ_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:40:44.164697+00:00
-- url     : https://prove2.me/theorems/d462fba0-7660-53bf-adda-b64290a276d7
-- title:
--   Abelian: two le order third Z add
-- statement:
--   The Abelian construction uses the two le order third Z add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L343-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L343-L350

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

theorem GroundTheory.Arith.Abelian.two_le_order_thirdZ_add :
    (2 : ℕ∞) ≤ MvPowerSeries.order (thirdZ W - (-MvPowerSeries.X 0 - MvPowerSeries.X 1)) := by sorry
