-- Prove2me | Theorems.hex_a6.hex_b9.Thm_MetricTesting_Characterization_tester_removal_bound
-- name    : MetricTesting.Characterization.tester_removal_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:52:24.040709+00:00
-- url     : https://prove2.me/theorems/a6b9e3d7-b31b-5113-9715-d22f5ef81b6d
-- title:
--   A one-sided $q$-query tester forces $\rho(\epsilon)\ge 2/(3\binom rk)$, $r=\max\{k,2q\}$
-- statement:
--   This is the converse modulus bound of the testing–removal equivalence.
--
--   Let $\mathcal P$ be the family defined by a permutation-invariant $k$-point predicate $\Phi$, with $\mathcal P_n\neq\emptyset$ for all $n\ge k$, and assume $\mathcal P$ is extendable. Fix $\epsilon>0$ and suppose that for every order $n\ge1$ there is a one-sided $q$-query $\epsilon$-tester for $\mathcal P_n$. Put $r=\max\{k,2q\}$. Then the removal modulus satisfies
--
--   $$\rho(\epsilon)\ge\frac{2}{3\binom rk}.$$
--
--   In particular one-sided testability with query complexity independent of $n$ implies removability.
--
--   **Formalization Note** The modulus is the `ENNReal` infimum `removalModulus F ε` over all orders $n\ge k$ and all $\epsilon$-far arrays of the violation density.
-- source:
--   Zihan Tan and Theo Teske, Metric Testing: A Characterization of One-Sided Testability, STOC 2027 submission #385, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/385.pdf, Theorem 3.4 (converse, bound on the removal modulus) and its proof, printed p.10 / PDF p.11

import Definitions.hex_0c.hex_54.Def_MetricTesting_Characterization_moduli
import Definitions.hex_a1.hex_6a.Def_MetricTesting_Characterization_sampling

set_option autoImplicit false

noncomputable section

namespace MetricTesting.Characterization

/-- Theorem 3.4, converse modulus bound (printed p.10 / PDF p.11). -/
theorem tester_removal_bound (F : LocalData) (hP : TargetsNonempty F) (hext : Extendable F)
    (ε : ℝ) (hε : 0 < ε) (q : ℕ) (hq : HasTester F ε q) :
    ENNReal.ofReal (2 / (3 * (Nat.choose (max F.k (2*q)) F.k : ℝ))) ≤
      removalModulus F ε := by sorry

end MetricTesting.Characterization
