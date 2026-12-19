-- Prove2me | Theorems.hex_65.hex_68.Thm_erdos400_factorial_excess_reduction
-- name    : erdos400_factorial_excess_reduction
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-19T04:53:56.627892+00:00
-- url     : https://prove2.me/theorems/65685bff-de22-5f4d-9fb8-cd50e6f57ef7
-- title:
--   Positivity and square-subsequence reduction for Erdos 400 (i)
-- statement:
--   Reduces the asymptotic summatory factorial excess to a lower bound at k=2 and convergence along perfect squares.

import Mathlib

open Nat Finset Filter
open scoped Asymptotics Topology

theorem erdos400_factorial_excess_reduction
    (hlow : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ x : ℕ in atTop,
      c₀ * x * Real.log x ≤ ∑ n ∈ Icc 1 x,
        ((sSup { ((∑ i, a i) - n) | (a : Fin 2 → ℕ) (_ : (∏ i, (a i) !) ∣ n !) } : ℕ) : ℝ))
    (hsq : ∀ k : ℕ, 2 ≤ k → ∃ L : ℝ,
      Tendsto (fun m : ℕ => (∑ n ∈ Icc 1 (m ^ 2),
        ((sSup { ((∑ i, a i) - n) | (a : Fin k → ℕ) (_ : (∏ i, (a i) !) ∣ n !) } : ℕ) : ℝ)) /
        (((m ^ 2 : ℕ) : ℝ) * Real.log ((m ^ 2 : ℕ) : ℝ))) atTop (𝓝 L)) :
    ∀ᵉ (k ≥ 2), ∃ c : ℝ,
      (fun x : ℕ ↦ (∑ n ∈ Icc 1 x,
        ((sSup { ((∑ i, a i) - n) | (a : Fin k → ℕ) (_ : (∏ i, (a i) !) ∣ n !) } : ℕ) : ℝ))) ~[atTop]
      (fun x : ℕ ↦ c * x * Real.log x) := by sorry
