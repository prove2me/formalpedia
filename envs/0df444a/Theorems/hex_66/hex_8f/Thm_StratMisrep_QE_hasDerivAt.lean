-- Prove2me | Theorems.hex_66.hex_8f.Thm_StratMisrep_QE_hasDerivAt
-- name    : StratMisrep.QE_hasDerivAt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:10:50.489334+00:00
-- url     : https://prove2.me/theorems/668f95f2-e44e-5eb2-bc13-355e5cff3ad2
-- title:
--   Derivative of the efficient interim allocation $Q_E$
-- statement:
--   Let $F$ be a distribution on $\Theta=[\underline\theta,\bar\theta]$ with density $f$, and let $n>k\ge 1$. The efficient interim allocation is
--
--   $$Q_E(\theta)=\sum_{j=0}^{k-1}\binom{n-1}{j}(1-F(\theta))^j F(\theta)^{n-1-j},$$
--
--   the probability that at most $k-1$ of the other $n-1$ agents have a higher type. If $\theta$ is an interior type at which $f$ is continuous, then $Q_E$ is differentiable at $\theta$ and
--
--   $$Q_E'(\theta)=f(\theta)\,(n-1)\binom{n-2}{k-1}(1-F(\theta))^{k-1}F(\theta)^{n-k-1}.$$
--
--   The factor $\binom{n-2}{k-1}(1-F)^{k-1}F^{n-k-1}$ is the probability that a binomial variable $B(n-2,1-F(\theta))$ equals $k-1$. In the replica economy with $zn$ agents and $zk$ items this is the formula the paper uses to show that $Q_{E,z}'$ vanishes away from the cutoff type $\theta_c$ as $z\to\infty$, which drives Theorem 4. A consequence is that $Q_E$ is nondecreasing.
--
--   **Formalization Note** The derivative is the two-sided derivative `HasDerivAt` at an interior type; continuity of $f$ at $\theta$ makes $F'(\theta)=f(\theta)$.
-- source:
--   Yingkai Li and Xiaoyun Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, Appendix D (Proof of Theorem 4), p. 37, displayed formula for Q'_{E,z}

import Mathlib
import Definitions.hex_62.hex_26.Def_StratMisrep_QE

namespace StratMisrep

theorem QE_hasDerivAt (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (θ : ℝ) (hθ : θ ∈ Set.Ioo D.lo D.hi) (hf : ContinuousAt D.f θ) :
    HasDerivAt (QE D n k)
      (D.f θ * (((n - 1 : ℕ) : ℝ) * ((n - 2).choose (k - 1) : ℝ) *
        (1 - D.cdf θ) ^ (k - 1) * D.cdf θ ^ (n - 1 - k))) θ := by sorry

end StratMisrep
