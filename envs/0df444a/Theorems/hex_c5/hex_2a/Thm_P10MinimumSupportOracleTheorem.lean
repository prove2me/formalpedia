-- Prove2me | Theorems.hex_c5.hex_2a.Thm_P10MinimumSupportOracleTheorem
-- name    : P10MinimumSupportOracleTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-16T23:26:57.519849+00:00
-- url     : https://prove2.me/theorems/c52a631c-6f35-5cc9-832b-03a55e2880e7
-- title:
--   A minimum-weight Boolean witness from exact-degree existence queries
-- statement:
--   Let $\mathcal A\ne\varnothing$ be a family of subsets of $[n]=\{0,\ldots,n-1\}$, and define the Boolean polynomial over $\mathbb F_2$
--
--   $$f_{\mathcal A}(x)=\sum_{T\in\mathcal A}\prod_{i\in T}x_i.$$
--
--   An exact-degree existence query, parameterized by $d$ and $U\subseteq[n]$, asks whether some $T\in\mathcal A$ has $|T|=d$ and $T\subseteq U$. The counted algorithm returns $S\in\mathcal A$ such that
--
--   $$f_{\mathcal A}(1_S)=1,\qquad |1_S|=|S|=\min_{f_{\mathcal A}(y)\ne0}|y|,$$
--
--   and makes exactly $2n+1$ such queries.
--
--   This gives a self-reduction from minimum-weight witness search to exact-degree existence queries. The query model treats each existence test as an oracle; the result makes no claim about the bit complexity of answering those queries or about a complete FBDD algorithm.
-- source:
--   P10 low-degree FBDD research: synthesis using the previously verified exact-size support extraction https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 and minimum-weight ANF witness https://prove2.me/theorems/1fba2205-96f5-5f9b-a9d9-5cb1f5ad6f99 .

import Definitions.hex_71.hex_dd.Def_P10MinimumSupport
open P10MinimumSupport
open P10AnfMinWeight

theorem P10MinimumSupportOracleTheorem {n : ℕ} (A : SparseBDD.Support n) (hA : A.Nonempty) : let r := minimumSupport A; ∃ S, r.1 = some S ∧ S ∈ A ∧ anfEval A (indicator S) ≠ 0 ∧ weight (indicator S) = S.card ∧ (∀ y : SparseBDD.X n, anfEval A y ≠ 0 → S.card ≤ weight y) ∧ r.2 = 2 * n + 1 := by sorry
