-- Prove2me | Theorems.hex_9f.hex_19.Thm_LonelyShift_obstruction
-- name    : LonelyShift.obstruction
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T17:29:02.077483+00:00
-- url     : https://prove2.me/theorems/9f19c53c-2c04-5365-88bb-cde92a840701
-- title:
--   Shifting off the grid forces a blocker in the class -2M
-- statement:
--   Let $k < q \le 2k$ with $q$ prime, $k \ge 2$, no speed divisible by $q$, and let $M = \max S$ be the only speed in its signed class mod $q$. If no time is lonely, some $v \in S$ has $v \equiv -2M \pmod q$ and $(2k - q)M < (q - k)v$.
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

theorem LonelyShift.obstruction {k q M : ℕ} {S : Finset ℕ} (hk2 : 2 ≤ k) (hp : q.Prime) (hk : k < q) (hu : q ≤ 2*k)
    (hn : ∀ v ∈ S, ¬ q ∣ v) (hm : M ∈ S) (hmax : ∀ v ∈ S, v ≤ M)
    (unique : ∀ v ∈ S, LonelyShift.cls q v = LonelyShift.cls q M → v = M) (fail : ¬ LonelyShift.Lonely k S) :
    ∃ v ∈ S, q ∣ v + 2*M ∧ (2*k-q)*M < (q-k)*v := by sorry
