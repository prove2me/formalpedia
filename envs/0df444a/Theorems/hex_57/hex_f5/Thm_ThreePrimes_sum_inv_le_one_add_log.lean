-- Prove2me | Theorems.hex_57.hex_f5.Thm_ThreePrimes_sum_inv_le_one_add_log
-- name    : ThreePrimes.sum_inv_le_one_add_log
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:15:35.479477+00:00
-- url     : https://prove2.me/theorems/57f51893-bc3c-5ff5-b59f-197386604297
-- title:
--   The harmonic sum bound
-- statement:
--   For every $J \in \mathbb N$, $\sum_{1 \le j \le J} 1/j \le 1 + \log J$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Spacing.lean#L30-L44

import Mathlib
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod

open Finset ElliottHalberstam
open ThreePrimes

theorem ThreePrimes.sum_inv_le_one_add_log (J : ℕ) : ∑ j ∈ Icc 1 J, (1 : ℝ) / j ≤ 1 + Real.log J := by sorry
