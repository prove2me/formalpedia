-- Prove2me | Theorems.hex_7f.hex_dd.Thm_PositivityTheory_HtPt_Ra_val_nat_le
-- name    : PositivityTheory.HtPt.Ra.val_nat_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:27:04.055628+00:00
-- url     : https://prove2.me/theorems/7fddde4e-d7ad-4c54-8d0d-b160aacd0ea7
-- title:
--   Ra: val nat le
-- statement:
--   The Ra construction uses the val nat le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RaTlog.lean#L75-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RaTlog.lean#L75-L75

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

theorem PositivityTheory.HtPt.Ra.val_nat_le (k : ℕ) : v (k : K) ≤ 1 := by sorry
