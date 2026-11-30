-- Prove2me | Theorems.hex_d9.hex_24.Thm_IdentityTesting39_ExactRadius_sec9_observation_closeness
-- name    : IdentityTesting39.ExactRadius.sec9_observation_closeness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:40:40.926961+00:00
-- url     : https://prove2.me/theorems/d924d086-c7f9-4bcd-a605-d700ca216296
-- title:
--   The independent product mixture is $O(\sqrt j)$-close to the null (§9.1)
-- statement:
--   Throughout, $q$ is a reference vector on a finite label set $\iota$, and a prepared two-point family $(\ell_i,u_i,\pi_i)$ describes independent scalar laws $U_i$ with $\mathbb P(U_i=\ell_i)=\pi_i$, $\mathbb P(U_i=u_i)=1-\pi_i$, mean $r_i=\pi_i\ell_i+(1-\pi_i)u_i$ and expected squared displacement $w_i=\mathbb E(U_i-q_i)^2$ (see the definition `IdentityTesting39_ExactRadius_Sec9Prior`). The costs are $T_q(r)=(r-q)^2/(r+q)$ and $\Phi_q(w)=w^2/(q^2+w)$.
--
--   There is an absolute constant $C>0$ with the following property. Let $q$ be a probability vector, $(\ell_i,u_i,\pi_i)$ a prepared two-point family, $n>0$ and $0\le j\le 1/128$, and assume
--
--   $$n\sum_i T_{q_i}(r_i)\le j,\qquad n^2\sum_i\Phi_{q_i}(w_i)\le j.$$
--
--   Let $P_U$ be the Poisson-$n$ observation law of the independent draw, i.e. the law of counts $X_i\sim\mathrm{Poi}(nU_i)$ averaged over $U$, and let $P_q$ be the product law $\bigotimes_i\mathrm{Poi}(nq_i)$. Then
--
--   $$\operatorname{TV}(P_U,P_q)\le C\sqrt j.$$
--
--   The proof compares $P_U$ with the product Poisson law at the mean intensities $nr_i$, using the $\chi^2$ bound (10) on local coordinates with $w_i<q_i^2/4$ and the total-variation bound (9) on the others, and then compares the mean law with the null by (11).
-- source:
--   Zhijie Zheng, An Exact-Radius Convex Characterization of Discrete Identity Testing, STOC 2027 submission #39, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/39.pdf, §9.1, second paragraph (printed p.12, PDF p.13), using displays (9), (10), (11)

import Definitions.hex_58.hex_cf.Def_IdentityTesting39_ExactRadius_Sec9Prior

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace IdentityTesting39.ExactRadius

/-- §9.1, second paragraph (printed p.12 / PDF p.13): the independent product mixture is
O(√j)-close to the product Poisson law at the mean intensities, which is √j-close to the null. -/
theorem sec9_observation_closeness :
    ∃ C : ℝ, 0 < C ∧
    ∀ (ι : Type) [Fintype ι] (q : ι → ℝ) (ε : ℝ) (ℓ u π : ι → ℝ) (n j : ℝ),
      ProbabilityVector q → PreparedLaws q ε ℓ u π → 0 < n → 0 ≤ j → j ≤ 1/128 →
      n * (∑ i, triangularCost (q i) (twoPointMean ℓ u π i)) ≤ j →
      n^2 * (∑ i, collisionCost (q i) (twoPointDisplacement q ℓ u π i)) ≤ j →
      MarkovChainCLT.tvDist (poissonMixture n (Measure.map (twoPointDraw ℓ u) (bernoulliProduct π)))
        (poissonExperiment n q) ≤ C * Real.sqrt j := by
  sorry

end IdentityTesting39.ExactRadius
