-- Prove2me | Theorems.hex_49.hex_17.Thm_PositivityTheory_HtPt_Ra_val_root
-- name    : PositivityTheory.HtPt.Ra.val_root
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:10:37.623992+00:00
-- url     : https://prove2.me/theorems/49178f2f-ce26-4f06-af25-3eb2eb5c6a83
-- title:
--   Ra: val root
-- statement:
--   The Ra construction uses the val root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RaTlog.lean#L93-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RaTlog.lean#L93-L95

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

theorem PositivityTheory.HtPt.Ra.val_root (p : ℕ) (hp : p ≠ 0) {x : K} (hx : x ^ p = 1) : v x = 1 := by sorry
