-- Prove2me | Theorems.hex_ad.hex_3a.Thm_ChoresWMMS_item_cost_lower_bound
-- name    : ChoresWMMS.item_cost_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:39:45.56912+00:00
-- url     : https://prove2.me/theorems/ad3a337d-029f-5b05-b15d-e5e7d3908506
-- title:
--   Single-item lower bound $\mathrm{WMMS}_i\ge w_i v_i(e)/\max_j w_j$ and the per-item $\alpha$-WMMS constraint
-- statement:
--   This lemma formalizes the observation behind Example 1 (Section 2.1, p. 6) and the technical overview (Section 2.2, p. 6): "allocating items to an agent with a very small weight might severely harm the approximation ratio." It gives a lower bound on WMMS from any single item, together with the obvious per-item constraint that an approximate WMMS allocation must satisfy.
--
--   Let $I=(N,M,w,v)$ have positive weights and nonnegative costs.
--
--   1. If $w_j\le W$ for all agents $a_j$ (for instance $W=w_1=\max_jw_j$), then for every agent $a_i$ and every item $e$
--   $$
--   \mathrm{WMMS}_i\ \ge\ \frac{w_i\,v_i(e)}{W}.
--   $$
--   2. If $A$ is an $\alpha$-WMMS allocation, then every item $e$ is given to an agent $a_j=A(e)$ with
--   $$
--   v_j(e)\le\alpha\,\mathrm{WMMS}_j.
--   $$
--
--   Together the two parts say that an item expensive for everyone can go only to agents whose WMMS is large. In Example 1 (right profile, $v(e)=\tfrac12$, weights $1-\epsilon$ and $\epsilon$), $\mathrm{WMMS}_2=\epsilon/(1-\epsilon)$ is tiny, so for any fixed $\alpha$ and small $\epsilon$ no item can go to $a_2$. This is the paper's remark that "an agent with negligible weight should not be assigned challenging tasks".
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 2.1, Example 1, p. 6 ('an agent with negligible weight should not be assigned challenging tasks'); Section 2.2 Technical Overview, p. 6; Definition 1, p. 6.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem item_cost_lower_bound {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hpos : ∀ j, 0 < I.w j)
    (hnn : ∀ i e, 0 ≤ I.v i e) :
    (∀ (i : N) (W : ℝ), (∀ j, I.w j ≤ W) → ∀ e, I.w i * I.v i e / W ≤ WMMS I i) ∧
      ∀ (α : ℝ) (A : M → N), IsApproxWMMS I α A → ∀ e, I.v (A e) e ≤ α * WMMS I (A e) := by sorry

end ChoresWMMS
