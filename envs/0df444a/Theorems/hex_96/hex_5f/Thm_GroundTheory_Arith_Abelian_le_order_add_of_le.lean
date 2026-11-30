-- Prove2me | Theorems.hex_96.hex_5f.Thm_GroundTheory_Arith_Abelian_le_order_add_of_le
-- name    : GroundTheory.Arith.Abelian.le_order_add_of_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:16:06.760058+00:00
-- url     : https://prove2.me/theorems/965fbf30-5686-518c-a4eb-9db10b24ae1c
-- title:
--   Abelian: le order add of le
-- statement:
--   The Abelian construction uses the le order add of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L293-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L293-L295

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

theorem GroundTheory.Arith.Abelian.le_order_add_of_le {n : ℕ∞} {f g : MvPowerSeries τ R} (hf : n ≤ MvPowerSeries.order f)
    (hg : n ≤ MvPowerSeries.order g) : n ≤ MvPowerSeries.order (f + g) := by sorry
