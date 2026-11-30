-- Prove2me | Theorems.hex_c4.hex_a7.Thm_GRH_nonprincipal_damped_prime_mass_tracks_corrected_ramp
-- name    : GRH.nonprincipal_damped_prime_mass_tracks_corrected_ramp
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T02:52:14.752337+00:00
-- url     : https://prove2.me/theorems/c4a796ec-4b66-54a1-81f1-98e23993d99f
-- title:
--   A single absolutely convergent signed prime sum tracks the corrected character ramp
-- statement:
--   For each nonprincipal character, tilt every prime weight by p to the power minus 1/k squared and clip its coefficient at min(p,k)/p. The corrected prime-only ramp plus this signed mass is bounded in absolute value by a character-dependent constant times the square root of k for all sufficiently large integers k.
-- source:
--   Analytic estimate for https://prove2.me/theorems/ba6d43a5-a1ac-42c8-9d2e-bf1831d487db using the square-root comparison https://prove2.me/theorems/922c108c-dd43-4d15-a870-c47d5fbcb184.

import Mathlib
open Finset Filter ArithmeticFunction
open scoped Topology

theorem GRH.nonprincipal_damped_prime_mass_tracks_corrected_ramp (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop,
      let u := ((k:ℝ)^2)⁻¹
      let w := fun n : ℕ => (if n.Prime then Real.log n else 0) * (χ (n:ZMod q)).re *
        (n:ℝ)^(-u) / n * (min n k : ℕ)
      let P := (∑ n ∈ range (k+1) with n.Prime, Real.log n * (χ (n:ZMod q)).re *
        max ((k:ℝ)/n-1) 0) + (k:ℝ)*((deriv χ.LFunction 1 / χ.LFunction 1).re +
        ∑' n : ℕ, (if n.Prime then 0 else vonMangoldt n) * (χ (n:ZMod q)).re/n)
      Summable w ∧ |P + ∑' n : ℕ, w n| ≤ C*Real.sqrt k := by sorry
