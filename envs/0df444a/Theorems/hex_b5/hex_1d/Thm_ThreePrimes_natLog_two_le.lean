-- Prove2me | Theorems.hex_b5.hex_1d.Thm_ThreePrimes_natLog_two_le
-- name    : ThreePrimes.natLog_two_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:17:36.756003+00:00
-- url     : https://prove2.me/theorems/b51d8ca9-811e-5ae1-a6f2-f8a03b5bdcaf
-- title:
--   ⌊log₂ N⌋ ≤ 2 log N
-- statement:
--   For every $N \in \mathbb N$, $\lfloor\log_2 N\rfloor \le 2\log N$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Reduction.lean#L200-L212

import Mathlib
import Definitions.hex_94.hex_fc.Def_TP_ThreePrimes_Reduction

open Finset ArithmeticFunction Filter Asymptotics
open ThreePrimes

theorem ThreePrimes.natLog_two_le (N : ℕ) : (Nat.log 2 N : ℝ) ≤ 2 * Real.log N := by sorry
