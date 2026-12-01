-- Prove2me | Theorems.hex_5f.hex_54.Thm_Kyprianou_Ch06_WorkerC1_meshContactTimeTruncationSplit
-- name    : Kyprianou.Ch06.WorkerC1.meshContactTimeTruncationSplit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:05:52.178547+00:00
-- url     : https://prove2.me/theorems/5f54fa36-9b07-5a0a-b88d-3a3bcdd4c8e8
-- title:
--   Contact-time truncation splits mesh total mass
-- statement:
--   Contact-time truncation: scaled total splits into head (T i <= t) and tail. Direct corollary of tsumTruncationSplitV3 for V=Z+B with T<=t interlacing. Keeps files under 100 lines.
-- source:
--   Kyprianou Ch.6 regular branch; board M16 post 0d1689fc interlace plan and 33a34c75 step 3 V=Z+B; time-split corollary of fe4038c5.

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
open Filter Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.meshContactTimeTruncationSplit
    (D : Nat → Real) (T : Nat → WithTop NNReal) (c : Real) (t : NNReal)
    (hsumm : Summable D) [DecidablePred (fun i => T i ≤ (t : WithTop NNReal))] :
    (c * ∑' i, D i) = (c * ∑' i, if T i ≤ (t : WithTop NNReal) then D i else 0) + (c * ∑' i, if T i ≤ (t : WithTop NNReal) then (0:Real) else D i) := by sorry
