-- Prove2me | Theorems.hex_8b.hex_31.Thm_ChoresWMMS_group_average_ratio
-- name    : ChoresWMMS.group_average_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:27:24.10826+00:00
-- url     : https://prove2.me/theorems/8b31447c-8efe-5e6b-9c55-13caeb31d1f1
-- title:
--   Group average bound: $\max_{a\in S} c_a/w_a \ge \sum_S c_a / \sum_S w_a$
-- statement:
--   This is the averaging estimate used in the proof of Claim 13 (Appendix C.1, pp. 33). There the paper says it "can estimate the worst approximation ratio among agents in $G_1$ ... by the average, that is, the cost of all items allocated to $G_1$ divided by the total weight of agents in $G_1$". The same estimate is applied to $G_p$ in the induction step, and it gives the constraints of the closing linear program.
--
--   Let $(N,M,w,v)$ be an instance with positive weights $w_a>0$ and nonnegative costs. Let $f(a,e)$ be any fractional assignment: $f(a,e)$ is the fraction of item $e$ given to agent $a$. The cost of agent $a$ is
--
--   $$
--   c_a=\sum_{e\in M}v_a(e)\,f(a,e).
--   $$
--
--   Let $S\subseteq N$ be a nonempty group of agents. Then the following hold.
--
--   1. Some agent of $S$ has unfairness ratio at least the group average:
--   $$
--   \exists\,a\in S:\qquad \frac{\sum_{b\in S}c_b}{\sum_{b\in S}w_b}\;\le\;\frac{c_a}{w_a}.
--   $$
--   2. Equivalently, for every $\alpha$: if $c_a\le\alpha\,w_a$ for all $a\in S$, then
--   $$
--   \sum_{b\in S}c_b\le\alpha\sum_{b\in S}w_b.
--   $$
--
--   So, to show that a (fractional) allocation is not better than $\alpha$-approximate for the agents of a group, it suffices to show that the group's total cost exceeds $\alpha$ times the group's total weight.
--
--   **Formalization Note** The fractional assignment is an arbitrary real function `f : N → M → ℝ`. No constraint on `f` is needed for this estimate. The weights must be positive (`Instance.Valid`); the costs' nonnegativity is not used.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix C.1, proof of Claim 13, p. 33: 'we can estimate the worst approximation ratio among agents in G1 ... by the average, that is, the cost of all items allocated to G1 divided by the total weight of agents in G1'; also used for G_p in the induction step.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem group_average_ratio {N M : Type} [Fintype N] [Fintype M] (I : Instance N M)
    (hV : I.Valid) (f : N → M → ℝ) (S : Finset N) (hS : S.Nonempty) :
    (∃ a ∈ S, (∑ b ∈ S, ∑ e, I.v b e * f b e) / (∑ b ∈ S, I.w b) ≤
        (∑ e, I.v a e * f a e) / I.w a) ∧
    (∀ α : ℝ, (∀ a ∈ S, ∑ e, I.v a e * f a e ≤ α * I.w a) →
        ∑ b ∈ S, ∑ e, I.v b e * f b e ≤ α * ∑ b ∈ S, I.w b) := by sorry

end ChoresWMMS
