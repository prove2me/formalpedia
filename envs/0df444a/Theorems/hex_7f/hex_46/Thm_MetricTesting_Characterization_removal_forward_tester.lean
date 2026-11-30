-- Prove2me | Theorems.hex_7f.hex_46.Thm_MetricTesting_Characterization_removal_forward_tester
-- name    : MetricTesting.Characterization.removal_forward_tester
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:52:25.163841+00:00
-- url     : https://prove2.me/theorems/7f468353-3600-51f9-b57f-a5e29c31375a
-- title:
--   Removability gives a one-sided tester with $\binom k2\lceil \log 3/\rho(\epsilon)\rceil$ queries
-- statement:
--   This is the forward implication of the testing–removal equivalence.
--
--   Let $\Phi$ be a permutation-invariant $k$-point predicate on arrays with values in $\Lambda\subseteq\mathbb R_{\ge0}$, let $\mathcal P=\{\mathcal P_n\}$ be the family of arrays all of whose $k$-point restrictions satisfy $\Phi$, and assume $\mathcal P_n\neq\emptyset$ for all $n\ge k$ and that $\Phi$ is a measurable subset of $\Lambda^{\binom{[k]}2}$. Fix $\epsilon>0$ and let
--
--   $$\rho(\epsilon)=\inf_{n\ge k,\ d(D,\mathcal P_n)>\epsilon}\operatorname{viol}(D)$$
--
--   be the removal modulus. If $\rho(\epsilon)>0$, then for every order $n\ge1$ there is a one-sided $\epsilon$-tester for $\mathcal P_n$ that makes at most
--
--   $$q=\binom k2\left\lceil\frac{\log 3}{\rho(\epsilon)}\right\rceil$$
--
--   queries (and $q=0$ when $\rho(\epsilon)=+\infty$, i.e. when no $\epsilon$-far inputs exist).
--
--   The tester samples $\lceil\log 3/\rho(\epsilon)\rceil$ independent uniform $k$-sets, queries all their pairs and rejects iff one of them violates $\Phi$; it is the constant-query half of the characterization of one-sided testability.
--
--   **Formalization Note** `HasTester F ε q` asks, for every $n\ge1$, for a randomized adaptive decision tree with an arbitrary probability seed space and a jointly measurable rule that stops within $q$ queries on every input and seed, has measurable accept/reject events, accepts every valid input with probability $1$ and rejects every $\epsilon$-far input with probability at least $2/3$.
-- source:
--   Zihan Tan and Theo Teske, Metric Testing: A Characterization of One-Sided Testability, STOC 2027 submission #385, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/385.pdf, Theorem 3.4 (forward implication) and the first paragraph of its proof, printed p.10 / PDF p.11

import Definitions.hex_0c.hex_54.Def_MetricTesting_Characterization_moduli
import Definitions.hex_a1.hex_6a.Def_MetricTesting_Characterization_sampling

set_option autoImplicit false

noncomputable section

namespace MetricTesting.Characterization

/-- Theorem 3.4, forward implication (printed p.10 / PDF p.11). -/
theorem removal_forward_tester (F : LocalData) (hP : TargetsNonempty F)
    (hmeas : PredicateMeasurable F) (ε : ℝ) (hε : 0 < ε)
    (hρ : 0 < removalModulus F ε) :
    HasTester F ε (removalQueryBound F ε) := by sorry

end MetricTesting.Characterization
