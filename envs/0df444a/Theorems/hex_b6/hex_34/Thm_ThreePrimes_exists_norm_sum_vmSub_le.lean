-- Prove2me | Theorems.hex_b6.hex_34.Thm_ThreePrimes_exists_norm_sum_vmSub_le
-- name    : ThreePrimes.exists_norm_sum_vmSub_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:18:45.573478+00:00
-- url     : https://prove2.me/theorems/b634a4a3-9581-578c-ada3-ed85ea7313cd
-- title:
--   ψ(x) − ⌊x⌋ = O(x/(log x)^A)
-- statement:
--   For every $A > 0$ there is $C > 0$ with
--   $$\Big|\sum_{1 \le n \le x} (\Lambda(n) - 1)\Big| \le \frac{Cx}{(\log x)^A}$$
--   for all $x \ge e$.
--
--   _Role:_ from the bound on $\sum v_k(n)$ with $k$ large, by partial summation against $(\log n)^{-k}$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/PNT.lean#L82-L213

import Mathlib
import Definitions.hex_80.hex_d5.Def_TP_ThreePrimes_PNT

open Finset
open scoped ArithmeticFunction.vonMangoldt
open ThreePrimes
open ElliottHalberstam

theorem ThreePrimes.exists_norm_sum_vmSub_le {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, Real.exp 1 ≤ x →
      ‖∑ n ∈ Ioc 0 ⌊x⌋₊, ((Λ n : ℂ) - 1)‖ ≤ C * x / Real.log x ^ A := by sorry
