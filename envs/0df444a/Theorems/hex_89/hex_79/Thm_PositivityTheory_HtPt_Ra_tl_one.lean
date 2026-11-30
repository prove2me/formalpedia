-- Prove2me | Theorems.hex_89.hex_79.Thm_PositivityTheory_HtPt_Ra_tl_one
-- name    : PositivityTheory.HtPt.Ra.tl_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:21:42.273802+00:00
-- url     : https://prove2.me/theorems/897974a9-bc12-4226-b3d2-5383d83c3ed1
-- title:
--   Ra: tl one
-- statement:
--   The Ra construction uses the tl one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RaTlog.lean#L128-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RaTlog.lean#L128-L131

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

theorem PositivityTheory.HtPt.Ra.tl_one (p : ℕ) : tl p (1 : K) = 0 := by sorry
