-- Prove2me | Theorems.hex_ac.hex_56.Thm_GroundTheory_Arith_Abelian_iotaN_of_le
-- name    : GroundTheory.Arith.Abelian.iotaN_of_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:07:55.187619+00:00
-- url     : https://prove2.me/theorems/ac56d54a-b3fa-5735-9935-9f8f403318f4
-- title:
--   Abelian: iota N of le
-- statement:
--   The Abelian construction uses the iota N of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplitVal.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplitVal.lean#L22-L23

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

theorem GroundTheory.Arith.Abelian.iotaN_of_le {n : ℕ} {a b : ℕ∞} (h : b ≤ a) : iotaN n a b = ((b.toNat : ℕ) : ZMod n) := by sorry
