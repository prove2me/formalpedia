-- Prove2me | Theorems.hex_a4.hex_97.Thm_PositivityTheory_HtPt_Ra_val_prim_pos
-- name    : PositivityTheory.HtPt.Ra.val_prim_pos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:10:19.825865+00:00
-- url     : https://prove2.me/theorems/a497f3ed-2442-5e35-88bb-18b089b8b19a
-- title:
--   Ra: val prim pos
-- statement:
--   The Ra construction uses the val prim pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RaTlog.lean#L176-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RaTlog.lean#L176-L178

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

theorem PositivityTheory.HtPt.Ra.val_prim_pos (p : ℕ) [Fact p.Prime] {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) : 0 < v (ζ - 1) := by sorry
