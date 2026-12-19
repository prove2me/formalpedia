-- Prove2me | Theorems.hex_c8.hex_aa.Thm_ChoresWMMS_claim_1_heavy_items
-- name    : ChoresWMMS.claim_1_heavy_items
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:55:47.138145+00:00
-- url     : https://prove2.me/theorems/c8aad351-74b3-5e89-a680-104e08e3a2b9
-- title:
--   Claim 1 proof: in a WMMS-defining partition, items costing $>r$ fit in agents of weight $>r$
-- statement:
--   This is the counting step in the proof of Claim 1 (Appendix B.1).
--
--   Let $(N, M, w, v)$ be an instance with positive weights and nonnegative additive costs. Let $a_i$ be an agent whose weighted maximin share equals her weight, $\mathrm{WMMS}_i = w_i$ (the proportional property of canonical instances). Let $\mathcal B = (B_j)_{j\in N}$ be a WMMS-defining partition for $a_i$, and let $r>0$. Then:
--
--   1. every bundle satisfies $v_i(B_j)\le w_j$;
--   2. every item $e$ with $v_i(e) > r$ lies in the bundle $B_j$ of an agent with $w_j > r$;
--   3. the items that are expensive for $a_i$ fit into the budget of the heavy agents:
--   $$\sum_{e\in M:\ v_i(e)>r} v_i(e)\;\le\;\sum_{j\in N:\ w_j>r} w_j ;$$
--   4. consequently, the number of items of cost at least $2r$ satisfies
--   $$2r\cdot\bigl|\{e\in M : v_i(e)\ge 2r\}\bigr| \;\le\; \sum_{j\in N:\ w_j>r} w_j .$$
--
--   In the proof of Claim 1, take $r = w_r$, so that the heavy agents are those of $G_1,\dots,G_{r-1}$. If some item $e_h$ with $h>L_r$ had cost more than $w_r$, then canonicity would give at least $L_r \ge (W_1+\dots+W_{r-1})/w_r$ items of cost at least $2w_r$. Item 4 would then give $2(W_1+\dots+W_{r-1})\le W_1+\dots+W_{r-1}$, the contradiction the paper derives.
--
--   **Formalization Note** A WMMS-defining partition is `IsWMMSDefining I i A`, i.e. $v_i(A_j)/w_j\le \mathrm{WMMS}_i/w_i$ for all $j$; with $\mathrm{WMMS}_i = w_i$ this is item 1. The statement is for an arbitrary finite instance; it does not assume canonicity.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix B.1, pp. 29-30, proof of Claim 1: 'By the definition, v_{i,j}(B_{p,q}) <= w_p for all bundles B_{p,q}, and thus the first h items cannot be in any B_{p,q} with p >= r ... v_{i,j}(B) >= sum_{t<=h} v_{i,j}(e_t) >= (sum_{t<r} W_t / w_r) * 2 w_r = 2 sum_{t<r} W_t. This leads to a contradiction because ... v_{i,j}(B) <= sum_{t<r} W_t'

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem claim_1_heavy_items {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (i : N) (hprop : WMMS I i = I.w i)
    (A : M → N) (hA : IsWMMSDefining I i A) (r : ℝ) (hr : 0 < r) :
    (∀ j, I.cost i (bundle A j) ≤ I.w j) ∧
    (∀ e, r < I.v i e → r < I.w (A e)) ∧
    ∑ e ∈ univ.filter (fun e => r < I.v i e), I.v i e ≤
      ∑ j ∈ univ.filter (fun j => r < I.w j), I.w j ∧
    (2 * r) * ((univ.filter (fun e => 2 * r ≤ I.v i e)).card : ℝ) ≤
      ∑ j ∈ univ.filter (fun j => r < I.w j), I.w j := by sorry

end ChoresWMMS
