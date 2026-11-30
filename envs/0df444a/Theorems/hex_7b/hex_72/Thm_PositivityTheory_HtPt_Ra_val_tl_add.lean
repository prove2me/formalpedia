-- Prove2me | Theorems.hex_7b.hex_72.Thm_PositivityTheory_HtPt_Ra_val_tl_add
-- name    : PositivityTheory.HtPt.Ra.val_tl_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:25:51.144594+00:00
-- url     : https://prove2.me/theorems/7b72ff15-c666-58f3-9a26-eab9f11f4322
-- title:
--   Ra: val tl add
-- statement:
--   The Ra construction uses the val tl add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RaTlog.lean#L199-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RaTlog.lean#L199-L215

import Mathlib
import Definitions.hex_67.hex_0d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RaTlog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ra
open Polynomial
variable {K : Type} [Field K] (v : Valuation K NNReal)

theorem PositivityTheory.HtPt.Ra.val_tl_add [CharZero K] (p : ℕ) [Fact p.Prime] (hp : v (p : K) < 1) {x y : K}
    (hx : x ^ p = 1) (hy : y ^ p = 1) : v (tl p (x * y) - tl p x - tl p y) ≤ v (p : K) := by sorry
