-- Prove2me | Theorems.hex_8c.hex_d9.Thm_ChoresWMMS_fractional_assignment_duality
-- name    : ChoresWMMS.fractional_assignment_duality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:25:57.476328+00:00
-- url     : https://prove2.me/theorems/8cd9f0e9-87d5-586e-84e2-eb5070736373
-- title:
--   LP duality for restricted fractional assignment: dual bound $\Rightarrow$ fractional allocation with loads $\le\beta w_i$
-- statement:
--   This is the linear-programming duality step behind the polynomial-time algorithm of Appendix A.2 (the generalized-assignment LP, p. 29). It is also behind the platform's $6$-WMMS existence proof, which follows the LP approach of Nguyen, Elbassioni and Rothe. It turns a *dual* inequality into a *primal* fractional assignment.
--
--   Let $N$ (agents) and $M$ (items) be finite, $w:N\to\mathbb R$ a budget vector, $c_{ih}\ge0$ the cost of item $h$ for agent $i$, and $\mathrm{elig}\subseteq N\times M$ an eligibility relation in which every item has at least one eligible agent. Let $\beta\in\mathbb R$. Suppose the weak-duality inequality
--   $$
--   \sum_{h\in M}p_h\ \le\ \beta\sum_{i\in N}\lambda_iw_i
--   $$
--   holds for every $\lambda\in\mathbb R^N_{\ge0}$ and every price vector $p\in\mathbb R^M_{\ge0}$ with $p_h\le\lambda_ic_{ih}$ for all eligible pairs $(i,h)$. Then there is a fractional assignment $x\in\mathbb R^{N\times M}_{\ge0}$ with
--
--   1. $x_{ih}=0$ whenever $(i,h)$ is not eligible;
--   2. $\sum_ix_{ih}=1$ for every item $h$;
--   3. $\sum_hc_{ih}x_{ih}\le\beta\,w_i$ for every agent $i$.
--
--   In words: if no choice of nonnegative agent multipliers lets the cheapest eligible prices exceed $\beta$ times the weighted budgets, then the restricted assignment LP with budgets $\beta w_i$ is feasible. Combined with the Shmoys–Tardos rounding, this is how fractional WMMS allocations are turned into integral ones.
--
--   **Formalization Note** The proof separates the compact convex set of load vectors of convex combinations of eligible integral assignments from the box $\{y\le\beta w\}$ (Hahn–Banach), rather than citing an LP duality theorem.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix A.2 (generalized assignment LP), p. 29; Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores' (LP relaxation and its dual), Sections 3-4.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem fractional_assignment_duality {N M : Type} [Fintype N] [Nonempty N] [DecidableEq N] [Fintype M] [DecidableEq M]
    (w : N → ℝ) (c : N → M → ℝ) (elig : N → M → Prop)
    [∀ i h, Decidable (elig i h)] (hel : ∀ h, ∃ i, elig i h) (β : ℝ)
    (hdual : ∀ lam : N → ℝ, (∀ i, 0 ≤ lam i) → ∀ p : M → ℝ, (∀ h, 0 ≤ p h) →
      (∀ i h, elig i h → p h ≤ lam i * c i h) → ∑ h, p h ≤ β * ∑ i, lam i * w i)
    (hc : ∀ i h, 0 ≤ c i h) :
    ∃ x : N → M → ℝ, (∀ i h, 0 ≤ x i h) ∧ (∀ i h, ¬ elig i h → x i h = 0) ∧
      (∀ h, ∑ i, x i h = 1) ∧ ∀ i, ∑ h, c i h * x i h ≤ β * w i := by sorry

end ChoresWMMS
