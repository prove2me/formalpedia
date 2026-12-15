-- Prove2me | Theorems.hex_d4.hex_54.Thm_Tao2026ADMM_twelve_cycle
-- name    : Tao2026ADMM.twelve_cycle
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:26:10.463285+00:00
-- url     : https://prove2.me/theorems/d454f128-26c2-5993-ad3d-476c2b1e5624
-- title:
--   Theorem 2.2: one fixed problem with a twelve-cycle for every gamma in [19/10, 2)
-- statement:
--   There are nonnegative polyhedral convex f, g on R^24 with (0,0) a global solution, and primal sequences xs, ys of exact period 12, such that for every gamma in [19/10, 2) there is a multiplier sequence zs of exact period 12 making (xs, ys, zs) an ADMM orbit (beta = 1) with unique subproblem minimizers.
-- source:
--   Min Tao, Short periodic counterexamples for multiplier-relaxed ADMM, arXiv:2612.20876 (2026), Theorem 2.2 (twelve:thm:main)

import Definitions.hex_07.hex_78.Def_Tao2026ADMM_Defs
import Mathlib

namespace Tao2026ADMM

open scoped RealInnerProductSpace
open Filter Topology

theorem twelve_cycle : ∃ f g : EuclideanSpace ℝ (Fin 24) → ℝ,
    IsPolyhedral f ∧ IsPolyhedral g ∧ ConvexOn ℝ Set.univ f ∧ ConvexOn ℝ Set.univ g ∧
    (∀ x, 0 ≤ f x) ∧ (∀ y, 0 ≤ g y) ∧ IsGlobalSolution f g 0 0 ∧
    ∃ xs ys : ℕ → EuclideanSpace ℝ (Fin 24), IsExactPeriod 12 xs ∧ IsExactPeriod 12 ys ∧
      ∀ γ ∈ Set.Ico (19/10 : ℝ) 2, ∃ zs : ℕ → EuclideanSpace ℝ (Fin 24),
        IsADMMOrbit f g 1 γ xs ys zs ∧ IsExactPeriod 12 zs ∧ HasUniqueUpdates f g 1 xs ys zs := by
  sorry

end Tao2026ADMM
