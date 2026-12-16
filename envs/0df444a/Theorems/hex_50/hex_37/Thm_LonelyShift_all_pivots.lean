-- Prove2me | Theorems.hex_50.hex_37.Thm_LonelyShift_all_pivots
-- name    : LonelyShift.all_pivots
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T17:30:25.910575+00:00
-- url     : https://prove2.me/theorems/503792b9-1daf-54d7-ba32-5c92ba86e500
-- title:
--   At q = 2k-1 every pivot has a violating speed in a failing instance
-- statement:
--   Let $q = 2k - 1$ be prime, $|S| \le k - 1$, no speed divisible by $q$, and $u \in S$. If no time is lonely, then with $a$ the inverse of $u$ mod $q$ some $v \in S$ violates the budget of `pivot`: $(q - r_v)ku < (q-k)v + qu$.
--
--   Source: Rasmus Østergaard, with assistance from ChatGPT, *Moving off a rational grid* (2026). These are conditional criteria for the integer-speed Lonely Runner problem: they say what a counterexample must look like at a prime modulus $q$ with $k < q \le 2k$ ($k$ runners counting the stationary one). They do not prove a new case of the conjecture, which is known up to 13 runners (Rosenfeld 2025; Trakulthongchai 2025; Sungkawichai and Trakulthongchai 2026). For related modular methods see J. Barajas and O. Serra, *The Lonely Runner with Seven Runners* (2008). Priority has not been established.
-- source:
--   Rasmus Østergaard (with assistance from ChatGPT), Moving off a rational grid: a perturbation criterion for the Lonely Runner problem, 2026

import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Definitions.hex_f8.hex_2e.Def_LonelyShift

theorem LonelyShift.all_pivots {k q u : ℕ} {S : Finset ℕ} (hk : 2 ≤ k) (hp : q.Prime) (hq : q+1 = 2*k)
    (hc : S.card ≤ k-1) (hn : ∀ v ∈ S, ¬ q ∣ v)
    (hu : u ∈ S) (fail : ¬ LonelyShift.Lonely k S) :
    ∃ a : ℕ, a < q ∧ u*a%q = 1 ∧ ∃ v ∈ S,
      (q-v*a%q)*k*u < (q-k)*v + q*u := by sorry
