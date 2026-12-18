-- Prove2me | Theorems.hex_b0.hex_b7.Thm_ChoresWMMS_wmms_partition_exact
-- name    : ChoresWMMS.wmms_partition_exact
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:07:51.001019+00:00
-- url     : https://prove2.me/theorems/b0b75e4b-feaf-55dc-8503-02544a5b5d1a
-- title:
--   Under properties (2)–(3), a WMMS-defining partition has $v_i(B_j)=w_j$ exactly
-- statement:
--   In an instance satisfying the normalization and proportionality properties, every WMMS-defining partition is an exact packing.
--
--   Let $I$ have positive weights with $\sum_j w_j=1$ and non-negative costs. Let $a_i$ be an agent with $v_i(M)=1$ and $\mathrm{WMMS}_i=w_i$; these are properties (2)–(3) of Appendix A.1, which every canonical instance satisfies. If $B=(B_1,\dots,B_n)$ is a WMMS-defining partition for $a_i$, i.e. $v_i(B_j)/w_j\le\mathrm{WMMS}_i/w_i$ for all $j$, then
--
--   $$
--   v_i(B_j)=w_j\qquad\text{for every } j,
--   $$
--
--   and consequently $\sum_{j\in S}v_i(B_j)=\sum_{j\in S}w_j$ for every set $S$ of agents.
--
--   This is the fact "$v_i(B^i_j)=w_j=w_1/2^p$" used in step $I_3\to I_4$ (Appendix A.1, p. 28). It is also the bound $v_i(B)=\sum_{q<p}\sum_r v_i(B_{q,r})\le\sum_{q<p}\sum_r w_q\le\sum_{q<p}W_q$ that closes the proof of Claim 6 (p. 13); there it holds with equality.
--
--   **Formalization Note.** A partition is a map `B : M → N`, and $B_j$ is `bundle B j`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix A.1, p. 28 ('Since instance I3 satisfies properties (1)-(3), v_i(B^i_j) = w_j = w_1/2^p'), and Section 4, p. 13, end of the proof of Claim 6 ('v_i(B) = sum_{q=1}^{p-1} sum_{r=1}^{n_q} v_i(B_{q,r}) <= sum sum w_q <= sum W_q')

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem wmms_partition_exact {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (hn : I.Normalized) (i : N)
    (hc : I.cost i univ = 1) (hw : WMMS I i = I.w i) (B : M → N)
    (hB : IsWMMSDefining I i B) :
    (∀ j, I.cost i (bundle B j) = I.w j) ∧
    ∀ S : Finset N, ∑ j ∈ S, I.cost i (bundle B j) = ∑ j ∈ S, I.w j := by sorry

end ChoresWMMS
