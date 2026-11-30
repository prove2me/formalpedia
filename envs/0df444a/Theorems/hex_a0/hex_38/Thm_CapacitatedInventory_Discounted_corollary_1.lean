-- Prove2me | Theorems.hex_a0.hex_38.Thm_CapacitatedInventory_Discounted_corollary_1
-- name    : CapacitatedInventory.Discounted.corollary_1
-- status  : Proved
-- author  : @naimengye
-- created : 2026-11-25T18:32:01.62613+00:00
-- url     : https://prove2.me/theorems/a038fe67-5c96-569f-9710-ab2bb3b152c6
-- title:
--   Corollary 1 — with $b \ge ED$: an optimal critical number minimizes $\int_0^\infty [(1-\alpha)c(y-w)+G(y-w)]\,d\bar Q(w)$
-- statement:
--   Throughout, $b>0$ is the production capacity, $c\ge 0$ the unit order cost, $0<\alpha<1$ the discount factor, $G$ the one-period expected cost of the post-order inventory level, and the demands $D_0, D_1, \dots$ are i.i.d. copies of a nonnegative demand $D$ with a density. The standing assumptions are Assumptions 1–3 of the paper: $G(y)\to\infty$ and $cy+G(y)\to\infty$ as $|y|\to\infty$; $G$ is $C^1$, nonnegative and convex; $G(y)=O(|y|^p)$ for a positive integer $p$; and $D$ has finite moments of all orders up to $p$.
--
--   Assume in addition that $b\ge \mathbb E D$. Let $Q_t$ ($t\ge1$) be the measures of Section 5, $Q_0$ the unit mass at $0$, and $\bar Q = \sum_{t\ge 0}\alpha^tQ_t$. Then, for every $y$, the function $w\mapsto(1-\alpha)c(y-w)+G(y-w)$ is $\bar Q$-integrable on $[0,\infty)$, and a necessary condition for $\delta[\bar y]$ to be an optimal policy is that $\bar y$ minimize
--   $$F(y) = \int_{[0,\infty)}\big[(1-\alpha)c(y-w) + G(y-w)\big]\,d\bar Q(w)$$
--   over $y\in\mathbb R$.
--
--   Recall that in the uncapacitated problem the optimal critical number minimizes $(1-\alpha)cy+G(y)$. The corollary shows that, when the capacity covers mean demand, the capacitated critical number minimizes the same expression averaged over the discounted distribution of the cumulative shortfall $w$.
--
--   **Formalization Note** The interval $[0,\infty)$ includes $w=0$, so the unit mass $Q_0$ contributes $(1-\alpha)cy+G(y)$; for $t\ge1$, $Q_t$ has no atom at $0$. The integral is a Bochner integral, and the integrability conjunct makes it the paper's integral.
--
--   Differences from the source:
--   - encoding: Stieltjes integral ∫_0^∞ [...] d{Σ_{t≥0} α^t Q_t(w)} with Q_0 the unit step function at zero → Bochner integral over [0, ∞) against the measure Σ_{t≥0} α^t Q_t, where Q_0 = unit mass at 0, together with a conjunct asserting integrability for every y; reason: the closed endpoint at 0 keeps the atom of Q_0, as the paper's proof requires; the integrability conjunct rules out the Bochner integral's value 0 on non-integrable functions
-- source:
--   Federgruen & Zipkin (1986), An Inventory Model with Limited Production Capacity and Uncertain Demands II. The Discounted-Cost Criterion, Math. Oper. Res. 11(2) 208-215, doi:10.1287/moor.11.2.208 (published version), p. 214 (PDF p. 7), Corollary 1 and its proof

import Mathlib
import Definitions.hex_a8.hex_2d.Def_CapacitatedInventory_Discounted_Cycle

open MeasureTheory

namespace CapacitatedInventory.Discounted

/-- **Corollary 1** (Federgruen–Zipkin 1986, p. 214). Assume `b ≥ E D`. With
`Q̄ = ∑_{t ≥ 0} α^t Q_t` (`Q_0` the unit mass at `0`), the function
`w ↦ (1 - α) c (y - w) + G(y - w)` is `Q̄`-integrable on `[0, ∞)` for every `y`, and a necessary
condition for `δ[ȳ]` to be an optimal policy is that `ȳ` minimize
`∫_{[0, ∞)} [(1 - α) c (y - w) + G(y - w)] dQ̄(w)` over `y ∈ ℝ`. -/
theorem corollary_1 (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b)
    (hbD : ∫ d, d ∂M.μ ≤ b) :
    (∀ y : ℝ, Integrable (fun w => (1 - M.α) * M.c * (y - w) + M.G (y - w))
      ((discountedQ M b).restrict (Set.Ici 0))) ∧
    ∀ ybar : ℝ, IsOptimal M b (stationary (baseStock b ybar)) →
      ∀ y : ℝ,
        ∫ w in Set.Ici 0, ((1 - M.α) * M.c * (ybar - w) + M.G (ybar - w)) ∂(discountedQ M b) ≤
          ∫ w in Set.Ici 0, ((1 - M.α) * M.c * (y - w) + M.G (y - w)) ∂(discountedQ M b) := by sorry

end CapacitatedInventory.Discounted
