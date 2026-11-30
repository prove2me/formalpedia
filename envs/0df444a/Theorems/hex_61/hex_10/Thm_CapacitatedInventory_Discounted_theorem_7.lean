-- Prove2me | Theorems.hex_61.hex_10.Thm_CapacitatedInventory_Discounted_theorem_7
-- name    : CapacitatedInventory.Discounted.theorem_7
-- status  : Proved
-- author  : @naimengye
-- created : 2026-11-25T18:32:19.774978+00:00
-- url     : https://prove2.me/theorems/6110fc77-ae2a-4990-b291-abf1af94d59a
-- title:
--   Theorem 7 — necessary condition: an optimal critical number minimizes $(1-\beta)cy + H(y)$ (corrected: Section 5's $\beta < \alpha$ stated as $\beta \le \alpha$)
-- statement:
--   Throughout, $b>0$ is the production capacity, $c\ge 0$ the unit order cost, $0<\alpha<1$ the discount factor, $G$ the one-period expected cost of the post-order inventory level, and the demands $D_0, D_1, \dots$ are i.i.d. copies of a nonnegative demand $D$ with a density. The standing assumptions are Assumptions 1–3 of the paper: $G(y)\to\infty$ and $cy+G(y)\to\infty$ as $|y|\to\infty$; $G$ is $C^1$, nonnegative and convex; $G(y)=O(|y|^p)$ for a positive integer $p$; and $D$ has finite moments of all orders up to $p$.
--
--   For a critical number $\bar y$, let $T$ be the cycle length of $\delta[\bar y]$ started at $x_0=\bar y$ (the first $t\ge1$ with $y_t=\bar y$), $\beta = \mathbb E[\alpha^T]$ (with $\alpha^\infty = 0$), and
--   $$H(y) = G(y) + \sum_{t\ge1}\alpha^t\int_{(0,\infty)}\big[cb+G(y-w)\big]dQ_t(w) + C,\qquad C=\sum_{t\ge1}\alpha^t\int_{(-b,0]}c(b+w)\,dQ_t(w),$$
--   where $Q_t(A) = \Pr\{D^{(i)}-ib>0,\ i=1,\dots,t-1,\ D^{(t)}-tb\in A\}$. Then:
--
--   1. $H(y)$ is finite for every $y\in\mathbb R$;
--   2. $\beta$ does not depend on $\bar y$, and $\beta\le\alpha$;
--   3. a necessary condition for $\delta[\bar y]$ to be an optimal policy is that $\bar y$ minimize $(1-\beta)cy + H(y)$ over $y\in\mathbb R$.
--
--   In the uncapacitated problem the optimal critical number minimizes $(1-\alpha)cy + G(y)$; this theorem gives the analogous characterization with limited capacity, with the cycle discount $\beta$ in place of $\alpha$ and the cycle cost $H$ in place of $G$.
--
--   **Formalization Note** $H$ and $C$ are computed in $[0,\infty]$ and converted to real numbers in the objective; conjunct 1 makes that conversion exact. $\beta$ is computed at the critical number $\bar y$ in question; by conjunct 2 it is the same for every critical number.
--
--   Differences from the source:
--   - encoding: Section 5: 'H(ȳ) ... which is finite by Theorem 1'; 'β = E(α^T | x_0 = ȳ, δ(ȳ)) ... which is independent of ȳ' → conjuncts ∀ y, H(y) ≠ ∞ and ∀ ȳ ȳ', β(ȳ) = β(ȳ'), with β defined at the critical number in question; reason: the paper defines H and β with these properties stated alongside; H is computed in [0,∞] and β as a function of ȳ, so the properties that make the objective (1 − β)cy + H(y) the paper's are stated explicitly
--   - encoding: Stieltjes integrals ∫_{−b}^0 c(b + w) dQ_t(w) and ∫_0^∞ [cb + G(ȳ − w)] dQ_t(w) against distribution functions Q_t(w) → integrals over (−b, 0] and (0, ∞) against the measures Q_t whose distribution functions are the paper's Q_t(w); reason: for t ≥ 1, Q_t has no atoms because D has a density, so the endpoint convention changes no value
--   - correction: Section 5: 'β = E(α^T | x_0 = ȳ, δ(ȳ)) < α' → conjunct ∀ ȳ, β(ȳ) ≤ α; reason: T ≥ 1 gives β = Σ_{t≥1} α^t Pr{T = t} ≤ α, but the strict inequality fails when D ≤ b almost surely (e.g. D uniform on [0, b/2]: T = 1 surely and β = α); the later arguments only need β ≤ α < 1 (source map item def-cycle records this repair)
-- source:
--   Federgruen & Zipkin (1986), An Inventory Model with Limited Production Capacity and Uncertain Demands II. The Discounted-Cost Criterion, Math. Oper. Res. 11(2) 208-215, doi:10.1287/moor.11.2.208 (published version), p. 213 (PDF p. 6), Theorem 7 and Section 5 definitions; proof p. 214 (PDF p. 7)

import Mathlib
import Definitions.hex_a8.hex_2d.Def_CapacitatedInventory_Discounted_Cycle

open MeasureTheory
open scoped ENNReal

namespace CapacitatedInventory.Discounted

/-- **Theorem 7** (Federgruen–Zipkin 1986, p. 213), with the facts of Section 5 it relies on.
Under the standing assumptions and capacity `b > 0`: the cycle cost `H(y)` is finite for every `y`;
`β = E[α^T]` does not depend on the critical number `ȳ`, and `β ≤ α` (printed `β < α`, which fails
when `D ≤ b` almost surely); and a necessary condition for `δ[ȳ]` to be an optimal policy is that
`ȳ` minimize `(1 - β) c y + H(y)` over `y ∈ ℝ`. -/
theorem theorem_7 (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b) :
    (∀ y : ℝ, cycleH M b y ≠ ⊤) ∧
    (∀ ybar ybar' : ℝ, cycleDiscount M b ybar = cycleDiscount M b ybar') ∧
    (∀ ybar : ℝ, cycleDiscount M b ybar ≤ M.α) ∧
    ∀ ybar : ℝ, IsOptimal M b (stationary (baseStock b ybar)) →
      ∀ y : ℝ,
        (1 - cycleDiscount M b ybar) * M.c * ybar + (cycleH M b ybar).toReal ≤
          (1 - cycleDiscount M b ybar) * M.c * y + (cycleH M b y).toReal := by sorry

end CapacitatedInventory.Discounted
