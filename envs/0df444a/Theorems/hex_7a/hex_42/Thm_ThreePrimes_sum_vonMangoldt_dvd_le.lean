-- Prove2me | Theorems.hex_7a.hex_42.Thm_ThreePrimes_sum_vonMangoldt_dvd_le
-- name    : ThreePrimes.sum_vonMangoldt_dvd_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:16:04.515901+00:00
-- url     : https://prove2.me/theorems/7a42aa0d-a350-534f-8ff1-e76d1769c879
-- title:
--   Prime powers of one prime up to N
-- statement:
--   For a prime $p$ and $N \in \mathbb N$, $\sum_{1 \le n \le N,\ p \mid n} \Lambda(n) \le \log N$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/MajorArcs.lean#L41-L74

import Mathlib
import Definitions.hex_15.hex_b0.Def_TP_ThreePrimes_MajorArcs

open Finset ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.sum_vonMangoldt_dvd_le {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ n ∈ (Ioc 0 N).filter (fun n ↦ p ∣ n), Λ n ≤ Real.log N := by sorry
