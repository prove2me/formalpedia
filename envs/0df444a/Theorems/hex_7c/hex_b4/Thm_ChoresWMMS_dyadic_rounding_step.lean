-- Prove2me | Theorems.hex_7c.hex_b4.Thm_ChoresWMMS_dyadic_rounding_step
-- name    : ChoresWMMS.dyadic_rounding_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:23:01.643812+00:00
-- url     : https://prove2.me/theorems/7cb4976c-9d05-5349-9e31-f459ea46dc8b
-- title:
--   Theorem 1, step $I_3\to I_4$: dyadic rounding and compensating items
-- statement:
--   This is the rounding step $I_3\to I_4$ in the proof of Theorem 1 (Appendix A.1). Costs are rounded down to dyadic fractions of $w_1$, and the lost cost is repaid by dyadic compensating items.
--
--   Let $w_1>0$ and let $B$ be a finite bundle of items with positive costs $v(e)$. Suppose the bundle's total cost is a dyadic fraction of $w_1$:
--
--   $$
--   v(B)=\sum_{e\in B}v(e)=\frac{w_1}{2^p}\qquad (p\in\mathbb N).
--   $$
--
--   For each $e\in B$ put $q_e=\big\lceil\log_{1/2}\big(v(e)/w_1\big)\big\rceil$ and $v'(e)=w_1/2^{q_e}$. Then:
--
--   1. each $q_e$ is a non-negative integer and
--   $$
--   \tfrac12\,v(e)<v'(e)\le v(e);
--   $$
--   2. there are finitely many positive integers $q_1,\dots,q_l$ such that
--   $$
--   v(B)-v'(B)=\sum_{t=1}^{l}\frac{w_1}{2^{q_t}}.
--   $$
--
--   Part 2 is what lets the paper add $l$ compensating items $e^{i,j}_1,\dots,e^{i,j}_l$ of cost $w_1/2^{q_t}$ to the bundle $B^i_j$. Agent $a_i$'s compensated bundle then has cost exactly $v(B^i_j)=w_j$, so WMMS is preserved. Part 1 gives the factor $2$ in Claim 12.
--
--   **Formalization Note.** The ceiling is `Int.ceil` of `Real.logb (1/2)`, and $v'(e)$ is an integer power. The compensating exponents are returned as a list of natural numbers, each at least $1$.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix A.1, pp. 27-28, step I3 -> I4: q = ceil(log_{1/2}(v_i(e)/w_1)), v'_i(e) = w_1/2^q, (1/2)v_i(e) < v'_i(e) <= v_i(e), and v_i(B^i_j) - v'_i(B^i_j) = sum_{t=1}^l w_1/2^{q_t} with positive integers q_t

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.BitIndices

namespace ChoresWMMS

theorem dyadic_rounding_step {ι : Type} (B : Finset ι) (v : ι → ℝ) (w1 : ℝ) (p : ℕ)
    (hw : 0 < w1) (hv : ∀ e ∈ B, 0 < v e) (hB : ∑ e ∈ B, v e = w1 / 2 ^ p) :
    (∀ e ∈ B, 0 ≤ ⌈Real.logb (1/2) (v e / w1)⌉ ∧
        v e / 2 < w1 / (2:ℝ) ^ ⌈Real.logb (1/2) (v e / w1)⌉ ∧
        w1 / (2:ℝ) ^ ⌈Real.logb (1/2) (v e / w1)⌉ ≤ v e) ∧
    ∃ qs : List ℕ, (∀ t ∈ qs, 1 ≤ t) ∧
      ∑ e ∈ B, v e - ∑ e ∈ B, w1 / (2:ℝ) ^ ⌈Real.logb (1/2) (v e / w1)⌉ =
        (qs.map fun t => w1 / (2:ℝ) ^ t).sum := by sorry

end ChoresWMMS
