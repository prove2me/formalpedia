-- Prove2me | Theorems.hex_99.hex_a3.Thm_ThreePrimes_sum_Icc_sF_eq
-- name    : ThreePrimes.sum_Icc_sF_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:17:15.233466+00:00
-- url     : https://prove2.me/theorems/99a37ba7-f494-591a-b14d-a4fd651bb0f9
-- title:
--   The truncated singular series as a sum over squarefree q
-- statement:
--   Let $\mathfrak s_N(q) = \mu(q)\,c_q(-N)/\varphi(q)^3$ (`sF`), where $c_q(n)$ is the Ramanujan sum, so that $\sum_q \mathfrak s_N(q)$ is the singular series of the ternary Goldbach problem. For all $N, P$,
--   $$\sum_{1 \le q \le P} \mathfrak s_N(q) = \sum_{t \subseteq \{p \le P\},\ \prod_{p \in t} p \le P} \mathfrak s_N\Big(\prod_{p \in t} p\Big).$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/SingularSeries.lean#L248-L279

import Mathlib
import Definitions.hex_c3.hex_6c.Def_TP_ThreePrimes_SingularSeries

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.sum_Icc_sF_eq (N P : ℕ) :
    ∑ q ∈ Icc 1 P, sF N q =
      ∑ t ∈ (primesLE P).powerset.filter (fun t ↦ ∏ p ∈ t, p ≤ P), sF N (∏ p ∈ t, p) := by sorry
