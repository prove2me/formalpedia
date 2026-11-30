-- Prove2me | Theorems.hex_8b.hex_c7.Thm_GroundTheory_Arith_Abelian_one_le_order_X_add_X
-- name    : GroundTheory.Arith.Abelian.one_le_order_X_add_X
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:42:01.618826+00:00
-- url     : https://prove2.me/theorems/8bc709ec-a11e-5360-8a8a-13a2425a9d5e
-- title:
--   Abelian: one le order X add X
-- statement:
--   The Abelian construction uses the one le order X add X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L352-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L352-L355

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

theorem GroundTheory.Arith.Abelian.one_le_order_X_add_X :
    (1 : ℕ∞) ≤ MvPowerSeries.order (MvPowerSeries.X 0 + MvPowerSeries.X 1 :
      MvPowerSeries (Fin 2) R) := by sorry
