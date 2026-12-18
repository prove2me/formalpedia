-- Prove2me | Theorems.hex_5e.hex_65.Thm_ChoresWMMS_a2_lp_infeasible
-- name    : ChoresWMMS.a2_lp_infeasible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:54:24.231837+00:00
-- url     : https://prove2.me/theorems/5e654623-4c72-5a70-b20e-7b8a4e7f274f
-- title:
--   The LP of Appendix A.2 can be infeasible for $\alpha>1$
-- statement:
--   The linear program written in the proof of Theorem 2 (Appendix A.2) can be infeasible even though an $\alpha$-WMMS allocation exists.
--
--   The LP in question, for an instance with agents $i$ and items $e_j$, is
--
--   $$
--   \sum_{j:\,v_i(e_j)\le \mathrm{WMMS}_i} v_i(e_j)\,x_{ij}\le\alpha\,\mathrm{WMMS}_i\ \ (\forall i),\qquad \sum_{i:\,v_i(e_j)\le \mathrm{WMMS}_i}x_{ij}=1\ \ (\forall j),\qquad x\ge 0 .
--   $$
--
--   There is an instance with two agents and two items, and positive weights and nonnegative costs, such that:
--   1. some allocation is $\tfrac{15}{13}$-WMMS;
--   2. the LP above with $\alpha=\tfrac{15}{13}$ has no feasible solution.
--
--   A witness has weights $w=(1,3)$ and costs $v_1=(5,8)$, $v_2=(13,5)$. Here $\mathrm{WMMS}_1=13/3$ and $\mathrm{WMMS}_2=15$. Agent 1 is eligible for no item, so agent 2 would have to take both items, at load $18>\tfrac{15}{13}\cdot 15$.
--
--   This shows that the sentence *"Because there exists an integral $\alpha$-approximate WMMS allocation, this program has at least one feasible solution"* needs the eligibility threshold $\alpha\,\mathrm{WMMS}_i$ instead of $\mathrm{WMMS}_i$ when $\alpha>1$. Rounding at that threshold still gives $2\alpha$ (see `ChoresWMMS.lp_round_two`).
--
--   **Formalization Note.** LP variables exist only for eligible pairs, so both sums range over the eligible pairs and the variables are indexed by all pairs.
-- source:
--   arXiv:2510.06581v2, Appendix A.2 (Proof of Theorem 2), p. 29: the first linear program and the sentence claiming its feasibility

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem a2_lp_infeasible :
    ∃ I : Instance (Fin 2) (Fin 2), I.Valid ∧ (∃ A : Fin 2 → Fin 2, IsApproxWMMS I (15 / 13) A) ∧
      ¬ ∃ x : Fin 2 → Fin 2 → ℝ, (∀ i j, 0 ≤ x i j) ∧
        (∀ j, ∑ i ∈ univ.filter (fun i => I.v i j ≤ WMMS I i), x i j = 1) ∧
        (∀ i, ∑ j ∈ univ.filter (fun j => I.v i j ≤ WMMS I i), I.v i j * x i j ≤
          15 / 13 * WMMS I i) := by sorry

end ChoresWMMS
