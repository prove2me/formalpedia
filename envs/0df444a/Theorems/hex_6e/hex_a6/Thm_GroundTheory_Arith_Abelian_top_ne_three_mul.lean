-- Prove2me | Theorems.hex_6e.hex_a6.Thm_GroundTheory_Arith_Abelian_top_ne_three_mul
-- name    : GroundTheory.Arith.Abelian.top_ne_three_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:09:36.4902+00:00
-- url     : https://prove2.me/theorems/6ea61338-ccc3-551b-ae76-4e959c7d2a31
-- title:
--   Abelian: top ne three mul
-- statement:
--   The Abelian construction uses the top ne three mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplitVal.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplitVal.lean#L14-L16

import Mathlib
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction
import Definitions.hex_0f.hex_ce.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplitVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsDiscreteValuationRing

theorem GroundTheory.Arith.Abelian.top_ne_three_mul (τ : ℕ) : (⊤ : ℕ∞) ≠ 3 * (τ : ℕ∞) := by sorry
