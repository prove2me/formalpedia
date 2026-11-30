-- Prove2me | Theorems.hex_ae.hex_79.Thm_GroundTheory_Arith_Abelian_le_order_mul_of_le
-- name    : GroundTheory.Arith.Abelian.le_order_mul_of_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:40:35.485545+00:00
-- url     : https://prove2.me/theorems/ae79725b-62b9-536d-a442-10965dc02062
-- title:
--   Abelian: le order mul of le
-- statement:
--   The Abelian construction uses the le order mul of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L301-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L301-L303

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

theorem GroundTheory.Arith.Abelian.le_order_mul_of_le {m n : ℕ∞} {f g : MvPowerSeries τ R} (hf : m ≤ MvPowerSeries.order f)
    (hg : n ≤ MvPowerSeries.order g) : m + n ≤ MvPowerSeries.order (f * g) := by sorry
