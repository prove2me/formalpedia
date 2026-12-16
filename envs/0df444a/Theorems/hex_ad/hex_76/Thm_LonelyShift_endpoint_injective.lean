-- Prove2me | Theorems.hex_ad.hex_76.Thm_LonelyShift_endpoint_injective
-- name    : LonelyShift.endpoint_injective
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T17:28:52.134712+00:00
-- url     : https://prove2.me/theorems/ad76702e-fb60-5b98-b193-e31e5eb9f8f6
-- title:
--   At q = 2k-1 each signed class has exactly one speed
-- statement:
--   If $q = 2k - 1$ is prime, $|S| \le k - 1$, no speed is divisible by $q$ and no time is lonely, then distinct speeds lie in distinct signed classes mod $q$.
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

theorem LonelyShift.endpoint_injective {k q : ℕ} {S : Finset ℕ} (hp : q.Prime) (hq : q+1 = 2*k) (hc : S.card ≤ k-1)
    (hn : ∀ v ∈ S, ¬ q ∣ v) (fail : ¬ LonelyShift.Lonely k S) :
    Set.InjOn (LonelyShift.cls q) (↑S : Set ℕ) := by sorry
