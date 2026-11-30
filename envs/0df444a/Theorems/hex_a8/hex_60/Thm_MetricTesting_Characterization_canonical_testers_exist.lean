-- Prove2me | Theorems.hex_a8.hex_60.Thm_MetricTesting_Characterization_canonical_testers_exist
-- name    : MetricTesting.Characterization.canonical_testers_exist
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:56:58.122712+00:00
-- url     : https://prove2.me/theorems/a86084e0-f77d-5952-bc5a-e2c6bd9a40aa
-- title:
--   Uniform induced $r$-submatrix inspection is a one-sided tester, $r=\max\{k,2q\}$
-- statement:
--   This is the canonical converse in the testing–removal equivalence (Theorem 3.4).
--
--   Let $\mathcal P$ be the family of arrays all of whose $k$-point restrictions satisfy a measurable permutation-invariant predicate $\Phi$, with $\mathcal P_n\ne\emptyset$ for $n\ge k$, and assume $\mathcal P$ is extendable. Fix $\epsilon>0$ and suppose that for every order $n\ge1$ there is a one-sided $q$-query $\epsilon$-tester. Put $r=\max\{k,2q\}$. Then for every $n\ge1$ the following canonical tester is a one-sided $\epsilon$-tester using at most $\binom r2$ queries: sample a uniformly random injection $f:[\min\{r,n\}]\hookrightarrow[n]$, query every entry of the induced submatrix $D[f]$, and reject if and only if $D[f]\notin\mathcal P_{\min\{r,n\}}$. In particular, when $n<r$ the whole matrix is inspected.
--
--   Thus any constant-query one-sided tester can be replaced by a non-adaptive tester that inspects a uniformly random induced submatrix of bounded size.
--
--   **Formalization Note** `CanonicalTesters F ε r` asserts, for each $n\ge1$, a random decision tree whose seed carries a measurable sampler with uniform law on injections $[\min\{r,n\}]\hookrightarrow[n]$, whose rule is literally the inspection decision tree `inspectionRule` of the sampled injection, and which satisfies `IsTester F ε (Nat.choose r 2)`.
-- source:
--   Zihan Tan and Theo Teske, Metric Testing: A Characterization of One-Sided Testability, STOC 2027 submission #385, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/385.pdf, Theorem 3.4 (canonical converse) and its proof, printed p.10 / PDF p.11

import Definitions.hex_0c.hex_54.Def_MetricTesting_Characterization_moduli
import Definitions.hex_a1.hex_6a.Def_MetricTesting_Characterization_sampling

set_option autoImplicit false

noncomputable section

namespace MetricTesting.Characterization

/-- Theorem 3.4, canonical converse (printed p.10 / PDF p.11): uniform induced
r-submatrix inspection, with full inspection when n < r, is a one-sided tester. -/
theorem canonical_testers_exist (F : LocalData) (hP : TargetsNonempty F)
    (hmeas : PredicateMeasurable F) (hext : Extendable F) (ε : ℝ) (hε : 0 < ε)
    (q : ℕ) (hq : HasTester F ε q) :
    CanonicalTesters F ε (max F.k (2*q)) := by sorry

end MetricTesting.Characterization
