-- Prove2me | Theorems.hex_82.hex_b7.Thm_MetricTesting_Characterization_canonical_rejection_le_submatrix
-- name    : MetricTesting.Characterization.canonical_rejection_le_submatrix
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:52:22.205049+00:00
-- url     : https://prove2.me/theorems/82b74df8-e8d9-5c55-a83a-cab39b58c7f3
-- title:
--   Symmetrized rejection is at most the probability of an invalid uniform $r$-submatrix
-- statement:
--   This is the inequality part of the canonical tester reduction (Lemma 3.2).
--
--   Assume the family $\mathcal P$ defined by a permutation-invariant $k$-point predicate $\Phi$ is extendable. Let $A$ be a one-sided $q$-query $\epsilon$-tester for arrays of order $n$, put $r=\max\{k,2q\}$ and assume $n\ge r$. Let $A^{\mathrm{sym}}$ be the tester that first applies a uniformly random permutation $\sigma$ of $[n]$ to the input and then runs $A$. Then for every input array $D$ of order $n$
--
--   $$\Pr[A^{\mathrm{sym}}\text{ rejects }D]\le\Pr_U\big[D[U]\notin\mathcal P_r\big],$$
--
--   where $U$ is a uniformly random $r$-subset of $[n]$ (represented by a uniformly random injection $[r]\hookrightarrow[n]$).
--
--   This is the key step converting an arbitrary adaptive one-sided tester into a removal bound: the symmetrized tester can only reject when a random induced $r$-submatrix is already invalid.
--
--   **Formalization Note** The left side is `symmetrizedRejection`, the average over all permutations $\sigma$ of the seed probability that $A$ rejects $D\circ\sigma$; the right side is `submatrixRejection`, the fraction of injections $f:[r]\hookrightarrow[n]$ with $D\circ f$ invalid. Only completeness, the stopping bound and the measurability of reject events of the tester are used.
-- source:
--   Zihan Tan and Theo Teske, Metric Testing: A Characterization of One-Sided Testability, STOC 2027 submission #385, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/385.pdf, Lemma 3.2 (inequality clause), printed pp.9-10 / PDF pp.10-11

import Definitions.hex_0c.hex_54.Def_MetricTesting_Characterization_moduli
import Definitions.hex_a1.hex_6a.Def_MetricTesting_Characterization_sampling

set_option autoImplicit false

noncomputable section

namespace MetricTesting.Characterization

/-- Lemma 3.2, inequality clause (printed p.9 / PDF p.10). -/
theorem canonical_rejection_le_submatrix (F : LocalData) (hext : Extendable F)
    (ε : ℝ) (q n : ℕ) (hn : max F.k (2*q) ≤ n) (A : RandomTree F.values n)
    (hA : IsTester F ε q A) (D : Array F.values n) :
    symmetrizedRejection F A q D ≤ submatrixRejection F (max F.k (2*q)) D := by sorry

end MetricTesting.Characterization
