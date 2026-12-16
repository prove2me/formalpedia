-- Prove2me | Theorems.hex_a9.hex_f4.Thm_LonelyShift_smallPrime
-- name    : LonelyShift.smallPrime
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T17:29:05.628079+00:00
-- url     : https://prove2.me/theorems/a9f418f8-bf24-5a00-bbb7-77fa1ddf669f
-- title:
--   No failure at a prime with k < q and 2q <= 3k when the top speed is alone in its class
-- statement:
--   If $q$ is prime with $k < q$ and $2q \le 3k$, $k \ge 2$, no speed is divisible by $q$, and $M = \max S$ is the only speed in its signed class mod $q$, then some time is lonely.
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

theorem LonelyShift.smallPrime {k q M : ℕ} {S : Finset ℕ} (hk : 2 ≤ k) (hp : q.Prime) (hlo : k < q) (hu : 2*q ≤ 3*k)
    (hn : ∀ v ∈ S, ¬ q ∣ v) (hm : M ∈ S) (hmax : ∀ v ∈ S, v ≤ M)
    (unique : ∀ v ∈ S, LonelyShift.cls q v = LonelyShift.cls q M → v = M) : LonelyShift.Lonely k S := by sorry
