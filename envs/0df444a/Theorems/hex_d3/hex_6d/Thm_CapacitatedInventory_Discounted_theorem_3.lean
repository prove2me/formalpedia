-- Prove2me | Theorems.hex_d3.hex_6d.Thm_CapacitatedInventory_Discounted_theorem_3
-- name    : CapacitatedInventory.Discounted.theorem_3
-- status  : Proved
-- author  : @naimengye
-- created : 2026-11-25T18:32:32.642293+00:00
-- url     : https://prove2.me/theorems/d36d26eb-31e4-4b0a-a3c3-8741bae3d895
-- title:
--   Theorem 3 — smaller capacity: higher finite-horizon costs and critical numbers
-- statement:
--   Throughout, $b>0$ is the production capacity, $c\ge 0$ the unit order cost, $0<\alpha<1$ the discount factor, $G$ the one-period expected cost of the post-order inventory level, and the demands $D_0, D_1, \dots$ are i.i.d. copies of a nonnegative demand $D$ with a density. The standing assumptions are Assumptions 1–3 of the paper: $G(y)\to\infty$ and $cy+G(y)\to\infty$ as $|y|\to\infty$; $G$ is $C^1$, nonnegative and convex; $G(y)=O(|y|^p)$ for a positive integer $p$; and $D$ has finite moments of all orders up to $p$.
--
--   Write $v_n(x;b)$ and $y_n^*(b)$ for the finite-horizon value functions and critical numbers computed with capacity $b$, all other data fixed. If $0<b_1<b_2$, then for all $n\ge 1$:
--
--   1. (a) $v_n(x;b_1)\ge v_n(x;b_2)$ for every $x\in\mathbb R$;
--   2. (b) $y_n^*(b_1)\ge y_n^*(b_2)$.
--
--   A tighter capacity raises the minimal finite-horizon costs and leads to stocking up to higher levels; Theorem 6 is the infinite-horizon counterpart of (b).
--
--   Differences from the source: none.
-- source:
--   Federgruen & Zipkin (1986), An Inventory Model with Limited Production Capacity and Uncertain Demands II. The Discounted-Cost Criterion, Math. Oper. Res. 11(2) 208-215, doi:10.1287/moor.11.2.208 (published version), p. 211 (PDF p. 4), Theorem 3; proof p. 212 (PDF p. 5)

import Mathlib
import Definitions.hex_a8.hex_2a.Def_CapacitatedInventory_Discounted_FiniteHorizon

namespace CapacitatedInventory.Discounted

/-- **Theorem 3** (Federgruen–Zipkin 1986, p. 211). Fix all model data except the capacity and
let `0 < b₁ < b₂`. Then for all `n ≥ 1`: (a) `v_n(x; b₁) ≥ v_n(x; b₂)` for every `x`;
(b) `y_n*(b₁) ≥ y_n*(b₂)`. -/
theorem theorem_3 (M : Data) (hM : M.Standing) (b₁ b₂ : ℝ) (hb₁ : 0 < b₁) (h₁₂ : b₁ < b₂) :
    ∀ n : ℕ, 1 ≤ n →
      (∀ x : ℝ, value M b₂ n x ≤ value M b₁ n x) ∧ yStar M b₂ n ≤ yStar M b₁ n := by sorry

end CapacitatedInventory.Discounted
