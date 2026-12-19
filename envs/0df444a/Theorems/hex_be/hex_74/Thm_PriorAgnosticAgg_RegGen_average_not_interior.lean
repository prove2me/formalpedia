-- Prove2me | Theorems.hex_be.hex_74.Thm_PriorAgnosticAgg_RegGen_average_not_interior
-- name    : PriorAgnosticAgg.RegGen_average_not_interior
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:14:54.449811+00:00
-- url     : https://prove2.me/theorems/be74d122-4274-59d5-9c4a-4a3ded00dd5a
-- title:
--   Arbitrarily small band-compatible perturbations of the average are not minimax
-- statement:
--   **The simple average lies on the boundary of the minimax set.** Let $R_{01}(f)$ be the worst-case expected squared regret of an aggregator $f$ in the two-expert model of Section 3 (binary state determined by the experts' joint information), and $R_{\mathrm{Gen}}(f)$ the worst case over all binary-state information structures (Section 4.2). Both have minimax value $\tfrac14$.
--
--   The simple average $\tfrac{x_1+x_2}2$ is minimax. Yet for every $\tau\in(0,\tfrac18]$ there is an aggregator $f$ with the following properties:
--
--   1. $f$ is jointly continuous;
--   2. $\bigl|f(x_1,x_2)-\tfrac{x_1+x_2}2\bigr|\le\tau$ for all $x_1,x_2$;
--   3. $f$ maps $[0,1]^2$ into $[0,1]$;
--   4. $f$ satisfies the necessary diagonal band $\min(\tfrac12,2x-\tfrac12)\le f(x,x)\le\max(\tfrac12,2x-\tfrac12)$ for every $x$;
--   5. $R_{01}(f)>\tfrac14$ and $R_{\mathrm{Gen}}(f)>\tfrac14$.
--
--   So arbitrarily small, band-compatible, continuous perturbations of the simple average lose minimaxity. The minimax set has empty interior around the average in the sup norm. An example is the tent profile $f=A+s_\tau(A-\tfrac12)$ with $A=\tfrac{x_1+x_2}2$ and
--   $$s_\tau(Y)=\max\bigl(0,\min(Y,2\tau-Y)\bigr)+\min\bigl(0,\max(Y,-2\tau-Y)\bigr).$$
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4; Section 3 (two-expert model with binary state)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_average_not_interior (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 8) :
    ∃ f : ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ => f p.1 p.2) ∧
      (∀ x y : ℝ, |f x y - (x + y) / 2| ≤ τ) ∧
      (∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, f x y ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ x : ℝ, min (1 / 2) (2 * x - 1 / 2) ≤ f x x ∧ f x x ≤ max (1 / 2) (2 * x - 1 / 2)) ∧
      ((1 / 4 : ℝ) : EReal) < Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
      ((1 / 4 : ℝ) : EReal) < RegGen.{u} f := by sorry
end PriorAgnosticAgg
