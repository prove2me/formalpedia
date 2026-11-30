-- Prove2me | Theorems.hex_63.hex_60.Thm_CapacitatedInventory_Discounted_theorem_5
-- name    : CapacitatedInventory.Discounted.theorem_5
-- status  : Proved
-- author  : @naimengye
-- created : 2026-11-25T18:33:22.575864+00:00
-- url     : https://prove2.me/theorems/63606c40-b9b8-587c-bb10-d3f3ebb19ec4
-- title:
--   Theorem 5 — the modified base-stock policy $\delta[y_\infty^*]$ is optimal
-- statement:
--   Throughout, $b>0$ is the production capacity, $c\ge 0$ the unit order cost, $0<\alpha<1$ the discount factor, $G$ the one-period expected cost of the post-order inventory level, and the demands $D_0, D_1, \dots$ are i.i.d. copies of a nonnegative demand $D$ with a density. The standing assumptions are Assumptions 1–3 of the paper: $G(y)\to\infty$ and $cy+G(y)\to\infty$ as $|y|\to\infty$; $G$ is $C^1$, nonnegative and convex; $G(y)=O(|y|^p)$ for a positive integer $p$; and $D$ has finite moments of all orders up to $p$.
--
--   Let $v_\infty = \lim_n v_n$ be the limit of the finite-horizon value functions, $J_\infty(y) = cy + G(y) + \alpha\,\mathbb E\,v_\infty(y-D)$, and $y_\infty^*$ the smallest global minimizer of $J_\infty$. Then $v_n\to v_\infty$ pointwise, $\mathbb E\,v_\infty(y-D)$ is finite for every $y$, the smallest minimizer $y_\infty^*$ exists, and the stationary modified base-stock policy $\delta[y_\infty^*]$ is optimal: for every initial inventory $x\in\mathbb R$ and every policy sequence $\bar\delta$,
--   $$B\big(x\mid\delta[y_\infty^*]\big)\le B(x\mid\bar\delta).$$
--
--   This is the main result of the paper: with limited production capacity and discounted costs over an infinite horizon, a stationary policy with a single critical number (order up to $y_\infty^*$, or as close as the capacity allows) is optimal among all feasible policies, and its critical number is the limit of the finite-horizon critical numbers.
--
--   Differences from the source:
--   - encoding: 'The policy δ[y_∞*] is optimal', with v_∞, J_∞ and y_∞* introduced in Theorem 4(a)-(b) → four conjuncts: v_n(x) → v_∞(x) for every x; d ↦ v_∞(y − d) is μ-integrable for every y; y_∞* is the least element of the set of minimizers of J_∞; δ[y_∞*] is optimal; reason: the first three conjuncts pin the definitions of v_∞ (a real supremum), J_∞ (a Bochner integral) and y_∞* (an infimum) to the paper's objects, so the goal is self-contained and not about a junk value
--   - encoding: δ[y_∞*] is optimal (least expected discounted cost) → B(x | δ[y_∞*]) ≤ B(x | δ̄) in [0,∞] for every x ∈ ℝ and every measurable Markov policy sequence δ̄ with δ_t(x) ∈ [x, x + b]; reason: the paper compares with all policy sequences of its class Δ; costs are in [0,∞], with the same values (Theorem 1 makes them finite)
-- source:
--   Federgruen & Zipkin (1986), An Inventory Model with Limited Production Capacity and Uncertain Demands II. The Discounted-Cost Criterion, Math. Oper. Res. 11(2) 208-215, doi:10.1287/moor.11.2.208 (published version), p. 213 (PDF p. 6), Theorem 5; v_∞, J_∞, y_∞* from Theorem 4, p. 212 (PDF p. 5)

import Mathlib
import Definitions.hex_71.hex_b0.Def_CapacitatedInventory_Discounted_InfiniteHorizon

open MeasureTheory Filter Topology

namespace CapacitatedInventory.Discounted

/-- **Theorem 5** (Federgruen–Zipkin 1986, p. 213): the policy `δ[y_∞*]` is optimal. Under the
standing assumptions and capacity `b > 0`: `v_n → v_∞` pointwise, `E v_∞(y - D)` is finite for
every `y`, `J_∞` has a smallest global minimizer `y_∞*`, and the stationary modified base-stock
policy `δ[y_∞*]` has the least expected discounted cost `B(x | ·)` among all policy sequences,
from every initial inventory `x`. -/
theorem theorem_5 (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b) :
    (∀ x : ℝ, Tendsto (fun n => value M b n x) atTop (𝓝 (vInf M b x))) ∧
    (∀ y : ℝ, Integrable (fun d => vInf M b (y - d)) M.μ) ∧
    IsLeast (minimizers (JInf M b)) (yInfStar M b) ∧
    IsOptimal M b (stationary (baseStock b (yInfStar M b))) := by sorry

end CapacitatedInventory.Discounted
