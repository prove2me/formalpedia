-- Prove2me | Theorems.hex_d3.hex_cf.Thm_CapacitatedInventory_Discounted_theorem_4
-- name    : CapacitatedInventory.Discounted.theorem_4
-- status  : Proved
-- author  : @naimengye
-- created : 2026-11-25T18:33:47.367848+00:00
-- url     : https://prove2.me/theorems/d3cf26c8-fcc6-410c-980d-d04c851b272c
-- title:
--   Theorem 4 — value iteration converges; optimality equation with a base-stock minimizer
-- statement:
--   Throughout, $b>0$ is the production capacity, $c\ge 0$ the unit order cost, $0<\alpha<1$ the discount factor, $G$ the one-period expected cost of the post-order inventory level, and the demands $D_0, D_1, \dots$ are i.i.d. copies of a nonnegative demand $D$ with a density. The standing assumptions are Assumptions 1–3 of the paper: $G(y)\to\infty$ and $cy+G(y)\to\infty$ as $|y|\to\infty$; $G$ is $C^1$, nonnegative and convex; $G(y)=O(|y|^p)$ for a positive integer $p$; and $D$ has finite moments of all orders up to $p$.
--
--   Let $v_n$, $y_n^*$ be the finite-horizon value functions and critical numbers, $v_\infty(x) = \sup_n v_n(x)$, $J_\infty(y) = cy + G(y) + \alpha\mathbb E v_\infty(y-D)$ and $y_\infty^*$ the smallest global minimizer of $J_\infty$. Then:
--
--   1. (a) The sequence $\{v_n\}$ converges pointwise to $v_\infty$; $v_\infty$ is convex, and $\lim_{|x|\to\infty}v_\infty(x)=\infty$.
--   2. (b) $\mathbb E\,v_\infty(y-D)$ is finite for every $y$, so $J_\infty$ is well defined; $J_\infty$ is convex, and some finite number achieves its global minimum, so the smallest minimizer $y_\infty^*$ exists.
--   3. (c) $\lim_{n\to\infty}y_n^* = y_\infty^*$.
--   4. (d) $v_\infty$ satisfies the optimality equation
--   $$v_\infty(x) = \min\{c(y-x)+G(y)+\alpha\,\mathbb E\,v_\infty(y-D) : y\in Y(x)\}\qquad(x\in\mathbb R),$$
--   and the minimum is achieved by the policy $\delta[y_\infty^*]$, i.e. at $y=\delta[y_\infty^*](x)$.
--
--   The infinite-horizon value function and the optimal critical number thus arise as limits of their finite-horizon counterparts, and $v_\infty$ solves the Bellman equation with a modified base-stock minimizer. Theorem 5 deduces optimality of $\delta[y_\infty^*]$ from this.
--
--   Differences from the source:
--   - encoding: v_∞ = lim v_n (a limit whose existence is part of (a)) → v_∞(x) := sup_n v_n(x) (real supremum), with (a) asserting that v_n(x) → v_∞(x); reason: the convergence conjunct pins the definition: a real supremum is 0 on an unbounded sequence, and convergence rules that out
--   - encoding: (b) 'J_∞ is well defined' (proof: E v_∞(y − D) < ∞ for all y) → d ↦ v_∞(y − d) is μ-integrable for every y; reason: the expectation in J_∞ is a Bochner integral, which is 0 on non-integrable functions
-- source:
--   Federgruen & Zipkin (1986), An Inventory Model with Limited Production Capacity and Uncertain Demands II. The Discounted-Cost Criterion, Math. Oper. Res. 11(2) 208-215, doi:10.1287/moor.11.2.208 (published version), p. 212 (PDF p. 5), Theorem 4 (a)-(d); proof pp. 212-213 (PDF pp. 5-6)

import Mathlib
import Definitions.hex_71.hex_b0.Def_CapacitatedInventory_Discounted_InfiniteHorizon

open MeasureTheory Filter Topology

namespace CapacitatedInventory.Discounted

/-- **Theorem 4** (Federgruen–Zipkin 1986, p. 212). Under the standing assumptions and capacity
`b > 0`:
(a) `v_n(x) → v_∞(x)` for every `x`; `v_∞` is convex and `v_∞(x) → ∞` as `|x| → ∞`;
(b) `E v_∞(y - D)` is finite for every `y`, so `J_∞(y) = c y + G(y) + α E v_∞(y - D)` is well
defined; `J_∞` is convex and has a smallest global minimizer `y_∞*`;
(c) `y_n* → y_∞*`;
(d) `v_∞` satisfies the optimality equation
`v_∞(x) = min {c (y - x) + G(y) + α E v_∞(y - D) : y ∈ Y(x)}` for every `x`, and the minimum
is attained at `y = δ[y_∞*](x)`. -/
theorem theorem_4 (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b) :
    -- (a)
    ((∀ x : ℝ, Tendsto (fun n => value M b n x) atTop (𝓝 (vInf M b x))) ∧
      ConvexOn ℝ Set.univ (vInf M b) ∧ Tendsto (vInf M b) (cocompact ℝ) atTop) ∧
    -- (b)
    ((∀ y : ℝ, Integrable (fun d => vInf M b (y - d)) M.μ) ∧
      ConvexOn ℝ Set.univ (JInf M b) ∧ IsLeast (minimizers (JInf M b)) (yInfStar M b)) ∧
    -- (c)
    Tendsto (fun n => yStar M b n) atTop (𝓝 (yInfStar M b)) ∧
    -- (d)
    (∀ x : ℝ,
      baseStock b (yInfStar M b) x ∈ feasibleSet b x ∧
      (∀ y ∈ feasibleSet b x,
        M.c * (baseStock b (yInfStar M b) x - x) + M.G (baseStock b (yInfStar M b) x) +
            M.α * ∫ d, vInf M b (baseStock b (yInfStar M b) x - d) ∂M.μ ≤
          M.c * (y - x) + M.G y + M.α * ∫ d, vInf M b (y - d) ∂M.μ) ∧
      vInf M b x =
        M.c * (baseStock b (yInfStar M b) x - x) + M.G (baseStock b (yInfStar M b) x) +
          M.α * ∫ d, vInf M b (baseStock b (yInfStar M b) x - d) ∂M.μ) := by sorry

end CapacitatedInventory.Discounted
