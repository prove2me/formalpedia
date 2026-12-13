-- Prove2me | Theorems.hex_5f.hex_69.Thm_ThreePrimes_eventually_log_pow_le_sqrt
-- name    : ThreePrimes.eventually_log_pow_le_sqrt
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:17:48.262258+00:00
-- url     : https://prove2.me/theorems/5f69e19e-eb60-5ed7-b47b-2aa9e465e96a
-- title:
--   6 (log N)⁴ ≤ ε√N eventually
-- statement:
--   For every $\varepsilon > 0$, $6(\log N)^4 \le \varepsilon\sqrt N$ for all sufficiently large $N$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Reduction.lean#L214-L226

import Mathlib
import Definitions.hex_94.hex_fc.Def_TP_ThreePrimes_Reduction

open Finset ArithmeticFunction Filter Asymptotics
open ThreePrimes

theorem ThreePrimes.eventually_log_pow_le_sqrt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 6 * Real.log N ^ 4 ≤ ε * Real.sqrt N := by sorry
