-- Prove2me | Theorems.hex_c7.hex_24.Thm_ThreePrimes_card_properPrimePow_le
-- name    : ThreePrimes.card_properPrimePow_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:17:36.901598+00:00
-- url     : https://prove2.me/theorems/c72446f0-5974-5fa9-84f0-3de0586243fd
-- title:
--   Counting proper prime powers
-- statement:
--   The number of $n \le N$ that are prime powers but not primes is at most $\lfloor\sqrt N\rfloor\lfloor\log_2 N\rfloor$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Reduction.lean#L30-L61

import Mathlib
import Definitions.hex_94.hex_fc.Def_TP_ThreePrimes_Reduction

open Finset ArithmeticFunction Filter Asymptotics
open ThreePrimes

theorem ThreePrimes.card_properPrimePow_le (N : ℕ) :
    ((Icc 1 N).filter ProperPrimePow).card ≤ Nat.sqrt N * Nat.log 2 N := by sorry
