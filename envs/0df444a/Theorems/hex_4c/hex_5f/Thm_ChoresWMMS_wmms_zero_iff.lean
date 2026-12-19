-- Prove2me | Theorems.hex_4c.hex_5f.Thm_ChoresWMMS_wmms_zero_iff
-- name    : ChoresWMMS.wmms_zero_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:09:31.715718+00:00
-- url     : https://prove2.me/theorems/4c5f06da-2a7d-551f-810a-55859b63f310
-- title:
--   $\mathrm{WMMS}_i=0\iff v_i(M)=0$; zero-cost agents are always satisfied
-- statement:
--   The step $I_2\to I_3$ of Appendix A.1 (p. 27) normalizes valuations by scaling "the value of each item for agent $a_i$ by $v_i(M)$". Definition 2 likewise requires $v_i(M)=1$. Both tacitly assume $v_i(M)>0$. This lemma handles the degenerate case: an agent with $v_i(M)=0$ has zero WMMS and is satisfied by every allocation, so she can be set aside before normalizing.
--
--   Let $I=(N,M,w,v)$ have positive weights, and let agent $a_i$ have nonnegative costs. Then:
--
--   1. $\mathrm{WMMS}_i=0$ if and only if $v_i(M)=0$;
--   2. $v_i(M)=0$ if and only if $v_i(e)=0$ for every item $e$;
--   3. if $v_i(M)=0$, then every allocation $A$ satisfies $v_i(A_i)\le\alpha\cdot\mathrm{WMMS}_i$ for every $\alpha\in\mathbb R$;
--   4. if $v_i(M)>0$, then $\mathrm{WMMS}_i>0$.
--
--   Part 4 guarantees that the ratio $v_i(A_i)/\mathrm{WMMS}_i$, the approximation ratio for agent $a_i$, is well defined for every agent with a nonzero total cost.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix A.1, step I2 -> I3 ('scale the value of each item for agent a_i by v_i(M)'), p. 27; Definition 2 (Normalized Valuations: v_i(M) = 1), p. 7; Section 2.1, p. 5.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem wmms_zero_iff {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hpos : ∀ j, 0 < I.w j) (i : N)
    (hnn : ∀ e, 0 ≤ I.v i e) :
    (WMMS I i = 0 ↔ I.cost i univ = 0) ∧ (I.cost i univ = 0 ↔ ∀ e, I.v i e = 0) ∧
      (I.cost i univ = 0 → ∀ (α : ℝ) (A : M → N), I.cost i (bundle A i) ≤ α * WMMS I i) ∧
      (0 < I.cost i univ → 0 < WMMS I i) := by sorry

end ChoresWMMS
