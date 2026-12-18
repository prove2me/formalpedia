-- Prove2me | Theorems.hex_aa.hex_8a.Thm_InterdepComplexity_needsQueries_of_sensitive_entries
-- name    : InterdepComplexity.needsQueries_of_sensitive_entries
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:45:52.961228+00:00
-- url     : https://prove2.me/theorems/aa8aad86-2334-5b7e-b000-3075f4dbc66d
-- title:
--   Adversary lemma: two families of sensitive entries force $B$ queries
-- statement:
--   This is the adversary (sensitivity) argument behind the query lower bound of Theorem 5.
--
--   Let $\mathcal F$ be a family of positive rational tables $v=(v_i(s))_{i\in[n],\,s\in[k]^n}$, accessed through an oracle that returns one entry $v_i(s)$ per query, and let $\mathrm{Correct}(v,r)$ say that $r$ is an acceptable answer on the table $v$. Let $B\in\mathbb R$. Suppose that:
--
--   1. there is a base table $\bar v\in\mathcal F$;
--   2. there are two finite sets $E_1,E_2\subseteq[n]\times[k]^n$ of entries with $|E_1|\ge B$ and $|E_2|\ge B$;
--   3. for every $e\in E_1$ (resp. $e\in E_2$) there is a table $w^{(1)}_e\in\mathcal F$ (resp. $w^{(2)}_e\in\mathcal F$) that coincides with $\bar v$ at every entry other than $e$;
--   4. no answer is correct simultaneously for $w^{(1)}_{e_1}$ and $w^{(2)}_{e_2}$, for any $e_1\in E_1$, $e_2\in E_2$.
--
--   Then every deterministic adaptive query algorithm (decision tree) that answers correctly on every table of $\mathcal F$ makes at least $B$ queries on some table of $\mathcal F$:
--   $$
--   \forall T\ \Big(\big(\forall v\in\mathcal F,\ \mathrm{Correct}(v, T(v))\big)\ \Longrightarrow\ \exists v\in\mathcal F,\ \#\mathrm{queries}(T,v)\ge B\Big).
--   $$
--
--   In the proof of Theorem 5 the family consists of monotone instances admitting a deterministic rule of ratio $1$, $\bar v$ is a base instance, and $E_1$, $E_2$ are entries whose modification forces two different outcomes at a fixed profile $\bar s$; the lemma turns this sensitivity structure into the $\Omega(k^n)$ query bound.
--
--   **Formalization Note** Decision trees, the oracle and `NeedsQueries` are those of `Definitions.Def_InterdepComplexity_QueryTrees`; agreement outside $e$ is stated through `oracleOf`.
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, proof of Theorem 5, pp. 29-30 (PDF 30-31): 'Then, we either need to query all the performance ratios where an instance from P1 differ from rho-bar, or all the performance ratios where an instance from P2 differ from rho-bar, otherwise one cannot compute the outcome x(s-bar).'

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_ae.hex_f5.Def_InterdepComplexity_QueryTrees

namespace InterdepComplexity

/-- Adversary (sensitivity) lower bound for query trees: if a base table `v̄` of the family has
two sets `E₁`, `E₂` of sensitive entries, each of size at least `B`, such that changing `v̄` at one
entry of `E₁` (resp. `E₂`) stays in the family, and no answer is correct both for a table
modified at an entry of `E₁` and for a table modified at an entry of `E₂`, then every query tree
correct on the family makes at least `B` queries on some table of the family. -/
theorem needsQueries_of_sensitive_entries {n k : ℕ} {R : Type}
    (Fam : Set (Fin n → Profile n k → ℚ))
    (Correct : (Fin n → Profile n k → ℚ) → R → Prop) (B : ℝ)
    (vbar : Fin n → Profile n k → ℚ) (hbar : vbar ∈ Fam)
    (E1 E2 : Finset (Fin n × Profile n k)) (h1 : B ≤ E1.card) (h2 : B ≤ E2.card)
    (w1 w2 : Fin n × Profile n k → (Fin n → Profile n k → ℚ))
    (hw1 : ∀ e ∈ E1, w1 e ∈ Fam ∧ ∀ q, q ≠ e → oracleOf (w1 e) q = oracleOf vbar q)
    (hw2 : ∀ e ∈ E2, w2 e ∈ Fam ∧ ∀ q, q ≠ e → oracleOf (w2 e) q = oracleOf vbar q)
    (hcorr : ∀ e1 ∈ E1, ∀ e2 ∈ E2, ∀ r, Correct (w1 e1) r → Correct (w2 e2) r → False) :
    NeedsQueries Fam Correct B := by sorry

end InterdepComplexity
