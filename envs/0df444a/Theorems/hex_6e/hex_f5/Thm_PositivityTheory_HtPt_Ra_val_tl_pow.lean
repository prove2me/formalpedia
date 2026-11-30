-- Prove2me | Theorems.hex_6e.hex_f5.Thm_PositivityTheory_HtPt_Ra_val_tl_pow
-- name    : PositivityTheory.HtPt.Ra.val_tl_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:21:50.326349+00:00
-- url     : https://prove2.me/theorems/6ef5ee32-c295-4e32-af9c-fa886c5507cc
-- title:
--   Ra: val tl pow
-- statement:
--   The Ra construction uses the val tl pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RaTlog.lean#L133-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RaTlog.lean#L133-L167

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

theorem PositivityTheory.HtPt.Ra.val_tl_pow [CharZero K] (p : ℕ) [Fact p.Prime] (hp : v (p : K) < 1) {x : K} (hx : v x = 1)
    (a : ℕ) : v (tl p (x ^ a) - tl p x * a) ≤ v (x - 1) ^ p := by sorry
