-- Prove2me | Theorems.hex_88.hex_e4.Thm_MetricTesting_Characterization_submatrix_violation_bound
-- name    : MetricTesting.Characterization.submatrix_violation_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:52:24.896063+00:00
-- url     : https://prove2.me/theorems/88e47a03-6c35-5c56-b620-e31f713ef324
-- title:
--   $\Pr_U[D[U]\notin\mathcal P_r]\le\binom rk\operatorname{viol}(D)$
-- statement:
--   Let $\Phi$ be a permutation-invariant $k$-point predicate, let $k\le r\le n$, and let $D$ be an array of order $n$ with violating $k$-sets $V(D)$ and violation density $\operatorname{viol}(D)=|V(D)|/\binom nk$. If $U$ is a uniformly random $r$-subset of $[n]$, then
--
--   $$\Pr_U\big[D[U]\notin\mathcal P_r\big]\le\sum_{T\in V(D)}\Pr[T\subseteq U]=\frac{|V(D)|\binom rk}{\binom nk}=\binom rk\operatorname{viol}(D).$$
--
--   This union bound turns the rejection probability of the canonical tester into a lower bound on the violation density.
--
--   **Formalization Note** The random $r$-set is represented by a uniformly random injection $f:[r]\hookrightarrow[n]$ (`submatrixRejection`), and the bound is stated in `ENNReal`.
-- source:
--   Zihan Tan and Theo Teske, Metric Testing: A Characterization of One-Sided Testability, STOC 2027 submission #385, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/385.pdf, proof of Theorem 3.4 (displayed union bound), printed p.10 / PDF p.11

import Definitions.hex_0c.hex_54.Def_MetricTesting_Characterization_moduli
import Definitions.hex_a1.hex_6a.Def_MetricTesting_Characterization_sampling

set_option autoImplicit false

noncomputable section

namespace MetricTesting.Characterization

/-- Union bound in the proof of Theorem 3.4 (printed p.10 / PDF p.11). -/
theorem submatrix_violation_bound (F : LocalData) (n r : ℕ) (hk : F.k ≤ r) (hr : r ≤ n)
    (D : Array F.values n) :
    submatrixRejection F r D ≤
      (Nat.choose r F.k : ENNReal) * ENNReal.ofReal (violationDensity F D) := by sorry

end MetricTesting.Characterization
