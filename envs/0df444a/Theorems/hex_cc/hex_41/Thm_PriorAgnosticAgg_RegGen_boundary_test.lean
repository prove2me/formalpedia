-- Prove2me | Theorems.hex_cc.hex_41.Thm_PriorAgnosticAgg_RegGen_boundary_test
-- name    : PriorAgnosticAgg.RegGen_boundary_test
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:11:23.908727+00:00
-- url     : https://prove2.me/theorems/cc41c595-ef8e-541a-a1ef-e3843b62466b
-- title:
--   Boundary test: one expert certain of the state
-- statement:
--   **Boundary test: what an aggregator may do when one expert is certain.** Let $\mathrm{Reg}_{\{0,1\}}(f)$ and $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over binary-state structures with states $\{0,1\}$ and over all binary-state structures (Section 4.2), respectively. For every $f$ and every $y\in[0,1]$:
--
--   1. (certainty of $0$)
--   $$\frac{(1-y)\bigl(f(0,y)^2+f(y,0)^2\bigr)+y\bigl(1-f(y,y)\bigr)^2}{2-y}\ \le\ \mathrm{Reg}_{\{0,1\}}(f)\ \le\ R_{\mathrm{Gen}}(f);$$
--   2. (certainty of $1$)
--   $$\frac{(1-y)\bigl((1-f(1,1-y))^2+(1-f(1-y,1))^2\bigr)+y\,f(1-y,1-y)^2}{2-y}\ \le\ \mathrm{Reg}_{\{0,1\}}(f)\ \le\ R_{\mathrm{Gen}}(f).$$
--
--   In particular, if $f$ is minimax-optimal ($R_{\mathrm{Gen}}(f)=\tfrac14$), then $f(0,y)$ cannot be too large when the other expert reports $0$ with certainty. For $f$ with $f(y,y)=y$ the condition reads
--   $$f(0,y)^2+f(y,0)^2\le\frac{(2-y)/4-y(1-y)^2}{1-y}\qquad(0\le y<1).$$
--   This test is decisive for quadratic perturbations of the arithmetic mean, where it locates the threshold found numerically by linear programming over all structures.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4, hard instance with Theta = {0,1}

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_boundary_test (f : ℝ → ℝ → ℝ) (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ((((1 - y) * (f 0 y ^ 2 + f y 0 ^ 2) + y * (1 - f y y) ^ 2) / (2 - y) : ℝ) : EReal)
        ≤ Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    ((((1 - y) * (f 0 y ^ 2 + f y 0 ^ 2) + y * (1 - f y y) ^ 2) / (2 - y) : ℝ) : EReal)
        ≤ RegGen.{u} f ∧
    ((((1 - y) * ((1 - f 1 (1 - y)) ^ 2 + (1 - f (1 - y) 1) ^ 2) + y * f (1 - y) (1 - y) ^ 2)
        / (2 - y) : ℝ) : EReal) ≤ Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    ((((1 - y) * ((1 - f 1 (1 - y)) ^ 2 + (1 - f (1 - y) 1) ^ 2) + y * f (1 - y) (1 - y) ^ 2)
        / (2 - y) : ℝ) : EReal) ≤ RegGen.{u} f := by sorry
end PriorAgnosticAgg
