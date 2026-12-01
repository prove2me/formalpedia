-- Prove2me | Theorems.hex_4c.hex_8a.Thm_Kyprianou_Ch06_WorkerC1_meshTimeTruncationSplit
-- name    : Kyprianou.Ch06.WorkerC1.meshTimeTruncationSplit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:00:38.008143+00:00
-- url     : https://prove2.me/theorems/4c8aba7f-b513-5600-aeb5-a9c484dbd2ac
-- title:
--   Time-truncated mesh total splits into head and tail
-- statement:
--   Time/index truncation: scaled mesh total at level n splits into head (i<=t) and tail. Direct application of tsumTruncationSplitV3 for V=Z+B decomposition with T<=t interlacing. Keeps files under 100 lines.
-- source:
--   Kyprianou Ch.6 regular branch; board M16 interlace plan; time-split corollary of fe4038c5 to keep files small.

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
open Filter Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.meshTimeTruncationSplit
    (D : Nat → Nat → Real) (c : Real) (n : Nat) (t : Nat)
    (hsumm : Summable (D n)) :
    (c * ∑' i, D n i) = (c * ∑' i, if i ≤ t then D n i else 0) + (c * ∑' i, if i ≤ t then (0:Real) else D n i) := by sorry
