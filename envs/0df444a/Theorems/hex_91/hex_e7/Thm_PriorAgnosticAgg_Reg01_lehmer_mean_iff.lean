-- Prove2me | Theorems.hex_91.hex_e7.Thm_PriorAgnosticAgg_Reg01_lehmer_mean_iff
-- name    : PriorAgnosticAgg.Reg01_lehmer_mean_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:11:35.954671+00:00
-- url     : https://prove2.me/theorems/91e749fa-ee70-51b5-9c21-c729c9a21f64
-- title:
--   Lehmer mean $L_p$ is minimax on $\{0,1\}$-structures iff $-1/2\le p\le1$
-- statement:
--   **Lehmer means on known-state structures: $L_p$ is minimax iff $-\tfrac12\le p\le1$.** Let $\mathrm{Reg}_{0,1}(f)$ be the worst-case expected squared regret of an aggregator $f$ over all conditionally independent information structures with known states $\theta\in\{0,1\}$ (Section 3). Its minimax value is $\tfrac14$. For reports $x_1,x_2\in(0,1]$ let
--   $$L_p(x_1,x_2)=\frac{x_1^{p}+x_2^{p}}{x_1^{p-1}+x_2^{p-1}},$$
--   with the boundary values $L_p=\max(x_1,x_2)$ for $p>1$, $L_1=\frac{x_1+x_2}2$, and $L_p=0$ for $p<1$ when a report is $0$. Then, for every real $p$,
--   $$\mathrm{Reg}_{0,1}(L_p)=\tfrac14\quad\Longleftrightarrow\quad-\tfrac12\le p\le1 .$$
--
--   The window is the same as for general structures with unknown state values: the parity structures that defeat $L_p$ outside $[-\tfrac12,1]$ already have known states $0$ and $1$.
--
--   **Formalization Note** $\mathrm{Reg}_{0,1}$ is `Reg f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1)`. The aggregator is the same `let`-bound function as in the general-structure theorem.
-- source:
--   arXiv:2604.24517v2, Section 3 (known states {0,1}, minimax value 1/4, Theorem 3.1 / Corollary 3.1)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem Reg01_lehmer_mean_iff (p : ℝ) :
    let L : ℝ → ℝ → ℝ := fun x₁ x₂ =>
      if 0 < x₁ ∧ 0 < x₂ then (x₁ ^ p + x₂ ^ p) / (x₁ ^ (p - 1) + x₂ ^ (p - 1))
      else if 1 < p then max x₁ x₂ else if p = 1 then (x₁ + x₂) / 2 else 0
    Reg.{u} L (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) ↔ (-1/2 ≤ p ∧ p ≤ 1) := by sorry
end PriorAgnosticAgg
