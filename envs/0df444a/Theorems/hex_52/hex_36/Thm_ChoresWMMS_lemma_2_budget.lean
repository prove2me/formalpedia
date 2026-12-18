-- Prove2me | Theorems.hex_52.hex_36.Thm_ChoresWMMS_lemma_2_budget
-- name    : ChoresWMMS.lemma_2_budget
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:25:56.011372+00:00
-- url     : https://prove2.me/theorems/52363ec0-98ec-53cd-8185-c28da4eaa1e6
-- title:
--   Lemma 2 counting identity: $W_1+\cdots+W_{i-1}=2^{i-2}=2w_i|B_i|=v_i(B_i)$
-- statement:
--   This is the counting identity at the core of the proof of Lemma 2 ($\mathrm{WMMS}_i=w_i$) for the hard instance of Theorem 4 (Section 5.1).
--
--   Let $0<\epsilon<1$, let $k>4/\epsilon^2$ be an integer, and set $\Delta=2^k$. Group $G_j$ has $n_j=\Delta^{j-1}$ agents of weight $w_j$, with $w_1=1$ and $w_j=2^{j-2}/n_j$ for $j\ge2$. Its total weight is $W_j=n_jw_j$. For $i\ge2$, let $B_i=M_1\cup\dots\cup M_{i-1}\cup T_i$. Then for every $2\le i\le k$,
--
--   $$
--   W_1+\cdots+W_{i-1}\;=\;2^{i-2}\;=\;2w_i\cdot|B_i|\;=\;v_i(B_i),\qquad |B_i|=\tfrac12\,n_i .
--   $$
--
--   Here $v_i(B_i)=\sum_{e\in B_i}v_i(e)$ is the cost of $B_i$ to an agent of $G_i$, who pays $2w_i$ for each item of $B_i$.
--
--   The identity says that, in the eyes of an agent of $G_i$, the items of $B_i$ exactly fill the groups $G_1,\dots,G_{i-1}$ up to their weights. This is the key step of the WMMS-defining partition in Lemma 2.
--
--   **Formalization Note.** $|B_i|$ is the number of items $x$ with `T4.inB i x = true`, and $W_j$ is written $\Delta^{j-1}\cdot w_j$. The count uses the natural-number definitions `T4.blockSize` and `T4.tSize` of the published instance. The hypothesis $k>4/\epsilon^2$ guarantees that $|T_i|$ is not truncated by natural-number subtraction (compare Inequality (3)).
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 5.1, proof of Lemma 2, pp. 17, display sum_{j<i} W_j = 2^{i-2} = 2 w_i |B_i| = v_i(B_i), with |B_i| = n_i/2 (p. 16)

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

namespace ChoresWMMS

open Finset

theorem lemma_2_budget (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) (hk : 4 / ε ^ 2 < k)
    (i : ℕ) (hi2 : 2 ≤ i) (hik : i ≤ k) :
    (∑ j ∈ Finset.Ico 1 i, ((2 : ℝ) ^ k) ^ (j - 1) * T4.weight k j) = 2 ^ (i - 2) ∧
      (Finset.univ.filter (fun x : T4Item k => T4.inB i x = true)).card = (2 ^ k) ^ (i - 1) / 2 ∧
      (2 : ℝ) ^ (i - 2) = 2 * T4.weight k i * (((2 ^ k) ^ (i - 1) / 2 : ℕ) : ℝ) ∧
      2 * T4.weight k i * (((2 ^ k) ^ (i - 1) / 2 : ℕ) : ℝ) =
        ∑ x ∈ Finset.univ.filter (fun x : T4Item k => T4.inB i x = true), T4.cost k i x := by sorry

end ChoresWMMS
