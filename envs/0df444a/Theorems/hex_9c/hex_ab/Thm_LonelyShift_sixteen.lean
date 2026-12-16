-- Prove2me | Theorems.hex_9c.hex_ab.Thm_LonelyShift_sixteen
-- name    : LonelyShift.sixteen
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T17:29:00.083849+00:00
-- url     : https://prove2.me/theorems/9cabfacb-a57d-51a8-85c1-a34b18fa8bd5
-- title:
--   A sufficient test for sixteen runners
-- statement:
--   For sixteen runners ($k = 16$, at most 15 speeds): if no speed is divisible by 31 and every speed $v \equiv -2M \pmod{31}$ (with $M = \max S$) satisfies $15v \le M$, then some time is lonely. This settles only the instances meeting these two conditions, not the sixteen-runner case.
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

theorem LonelyShift.sixteen {M : ℕ} {S : Finset ℕ} (hc : S.card ≤ 15) (hn : ∀ v ∈ S, ¬ 31 ∣ v)
    (hm : M ∈ S) (hmax : ∀ v ∈ S, v ≤ M)
    (exclude : ∀ v ∈ S, 31 ∣ v + 2*M → 15*v ≤ M) : LonelyShift.Lonely 16 S := by sorry
