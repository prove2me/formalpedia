-- Prove2me | Theorems.hex_b5.hex_c0.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sum_divisors_mobius
-- name    : Airr_9GB8VE.ElementaryNumberTheoryCore.sum_divisors_mobius
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:53:14.139853+00:00
-- url     : https://prove2.me/theorems/b5c0acaa-788a-5d11-94e0-b976def5268b
-- title:
--   Sum divisors mobius: Theorem D5 (Exact Möbius Divisor Cancellation): For every `n ≥ 1`,
-- statement:
--   Theorem D5 (Exact Möbius Divisor Cancellation): For every `n ≥ 1`,
--       `∑_{d ∣ n} μ(d) = 1` if `n = 1` and `0` if `n > 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9GB8VE.ElementaryNumberTheoryCore.sum_divisors_mobius` from `lean/ElementaryNumberTheoryCore.lean` (`ARR-2026-4TDCQEMJQ19GB8VE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean#L2194-L2278

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem Airr_9GB8VE.ElementaryNumberTheoryCore.sum_divisors_mobius (n : Nat) (hn : 1 ≤ n) :
    sum1ToInt (fun d => if d ∣ n then mobius d else 0) n = if n = 1 then 1 else 0 := by sorry
