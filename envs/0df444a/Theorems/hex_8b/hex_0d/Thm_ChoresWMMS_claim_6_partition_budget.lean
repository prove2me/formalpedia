-- Prove2me | Theorems.hex_8b.hex_0d.Thm_ChoresWMMS_claim_6_partition_budget
-- name    : ChoresWMMS.claim_6_partition_budget
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:52:21.437558+00:00
-- url     : https://prove2.me/theorems/8b0da317-b8f4-59b1-8817-bcef8cb128d9
-- title:
--   Claim 6: a WMMS partition gives groups $G_1..G_{p-1}$ items of cost at most $\sum_{q<p}W_q$
-- statement:
--   This is the upper bound that closes the contradiction in the proof of Claim 6 (Section 4.2, p. 13): "This leads to a contradiction because $B$ being a WMMS partition requires that
--   $$
--   v_i(\bar B)=\sum_{q=1}^{p-1}\sum_{r=1}^{n_q}v_i(B_{q,r})\le\sum_{q=1}^{p-1}\sum_{r=1}^{n_q}w_q\le\sum_{q=1}^{p-1}W_q\,\text{''},
--   $$
--   where $\bar B=\bigcup_{q<p}\bigcup_{r}B_{q,r}$ is the union of the bundles that the partition gives to the agents of the groups $G_1,\dots,G_{p-1}$. The same bound is used in the proof of Claim 1 (Appendix B.1).
--
--   Let $a$ be an agent with $\mathrm{WMMS}_a=w_a$ (as in a canonical instance), and let $B=(B_b)_{b\in N}$ be a WMMS-defining partition for $a$, i.e. $v_a(B_b)/w_b\le\mathrm{WMMS}_a/w_a$ for all $b$. For every $p$:
--
--   1. every bundle is within its owner's weight: $v_a(B_b)\le w_b$ for all agents $b$;
--   2. the cost of $\bar B$ is the sum of the bundle costs,
--   $$
--   v_a(\bar B)=\sum_{b\in G_1\cup\dots\cup G_{p-1}}v_a(B_b);
--   $$
--   3. consequently
--   $$
--   v_a(\bar B)\le\sum_{q=1}^{p-1}W_q .
--   $$
--
--   **Formalization Note** Partitions are maps $B:M\to N$ with $B_b=$ `bundle B b`. The agents of $G_1\cup\dots\cup G_{p-1}$ form `agentsInGroups I 1 p`, and $\bar B$ is the set of items $e$ with $B(e)$ in that set. Only positivity of the weights (`I.Valid`) and $\mathrm{WMMS}_a=w_a$ are assumed.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4.2, proof of Claim 6, p. 13: 'This leads to a contradiction because B being a WMMS partition requires that v_i(B) = sum_{q=1}^{p-1} sum_{r=1}^{n_q} v_i(B_{q,r}) <= sum_{q=1}^{p-1} sum_{r=1}^{n_q} w_q <= sum_{q=1}^{p-1} W_q.' (same step in Appendix B.1, proof of Claim 1, p. 30)

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem claim_6_partition_budget {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hv : I.Valid)
    (a : Fin n) (hW : WMMS I a = I.w a) (B : Fin m → Fin n) (hB : IsWMMSDefining I a B)
    (p : ℕ) :
    (∀ b, I.cost a (bundle B b) ≤ I.w b) ∧
    I.cost a (univ.filter fun e => B e ∈ agentsInGroups I 1 p) =
      ∑ b ∈ agentsInGroups I 1 p, I.cost a (bundle B b) ∧
    I.cost a (univ.filter fun e => B e ∈ agentsInGroups I 1 p) ≤
      ∑ q ∈ Ico 1 p, groupTotal I q := by sorry

end ChoresWMMS
