-- Prove2me | Theorems.hex_73.hex_9c.Thm_Sublemma_MO_mo_376903
-- name    : Sublemma.MO.mo_376903
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:03.069795+00:00
-- url     : https://prove2.me/theorems/739c7987-a8ef-5553-ba58-b7122b73b9f7
-- title:
--   A small smooth perturbation that changes the zero set
-- statement:
--   Construct a smooth real function with nowhere vanishing derivative and empty zero set such that for every $\varepsilon>0$ another smooth function with nowhere vanishing derivative lies at constant distance in $(0,\varepsilon)$ and has a nonempty, nonhomeomorphic zero set.
-- source:
--   https://mathoverflow.net/questions/376903

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

open scoped ContDiff

namespace Sublemma.MO
theorem mo_376903 : ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧
      (∀ x : ℝ, deriv Φ x ≠ 0) ∧
      (¬ ∃ x : ℝ, Φ x = 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ Ψ : ℝ → ℝ,
        ContDiff ℝ ∞ Ψ ∧
        (∀ x : ℝ, deriv Ψ x ≠ 0) ∧
        (∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ ∀ x : ℝ, dist (Φ x) (Ψ x) = δ) ∧
        (∃ x : ℝ, Ψ x = 0) ∧
        ¬ Nonempty ({x : ℝ // Φ x = 0} ≃ₜ {x : ℝ // Ψ x = 0}) := by sorry
end Sublemma.MO
