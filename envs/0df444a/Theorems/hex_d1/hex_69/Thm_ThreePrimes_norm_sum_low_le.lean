-- Prove2me | Theorems.hex_d1.hex_69.Thm_ThreePrimes_norm_sum_low_le
-- name    : ThreePrimes.norm_sum_low_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:16:30.699897+00:00
-- url     : https://prove2.me/theorems/d16934f8-20d7-5f1f-89c9-4e1b722237cf
-- title:
--   The trivial part of Vaughan's identity
-- statement:
--   For all $N, V$ and $\alpha$, $\big|\sum_{1 \le n \le \min(N, V)} \Lambda(n)e(n\alpha)\big| \le V\log N$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Vinogradov.lean#L74-L98

import Mathlib
import Definitions.hex_04.hex_2f.Def_TP_ThreePrimes_Vinogradov

open Finset Complex ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ThreePrimes

theorem ThreePrimes.norm_sum_low_le (N V : ℕ) (α : ℝ) :
    ‖∑ n ∈ Ioc 0 N, (low Λ V n : ℂ) * e (n * α)‖ ≤ V * Real.log N := by sorry
