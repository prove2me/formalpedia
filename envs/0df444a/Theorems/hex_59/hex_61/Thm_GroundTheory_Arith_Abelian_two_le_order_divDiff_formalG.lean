-- Prove2me | Theorems.hex_59.hex_61.Thm_GroundTheory_Arith_Abelian_two_le_order_divDiff_formalG
-- name    : GroundTheory.Arith.Abelian.two_le_order_divDiff_formalG
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:41:57.481306+00:00
-- url     : https://prove2.me/theorems/596143e0-e4af-5488-90a0-f0a1444996b0
-- title:
--   Abelian: two le order div Diff formal G
-- statement:
--   The Abelian construction uses the two le order div Diff formal G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L448-L465
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L448-L465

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

theorem GroundTheory.Arith.Abelian.two_le_order_divDiff_formalG :
    (2 : ℕ∞) ≤ MvPowerSeries.order (divDiff (formalG W) -
      (MvPowerSeries.C 1 * MvPowerSeries.X 0 + MvPowerSeries.C 1 * MvPowerSeries.X 1)) := by sorry
