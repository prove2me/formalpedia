-- Prove2me | Theorems.hex_c4.hex_75.Thm_IdentityTesting39_ExactRadius_sec9_eq_16_17_bad_event
-- name    : IdentityTesting39.ExactRadius.sec9_eq_16_17_bad_event
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:40:08.611802+00:00
-- url     : https://prove2.me/theorems/c4750c26-6379-4184-afa2-299679db4317
-- title:
--   Second-moment bounds (16) and the bad event (17)
-- statement:
--   Throughout, $q$ is a reference vector on a finite label set $\iota$, and a prepared two-point family $(\ell_i,u_i,\pi_i)$ describes independent scalar laws $U_i$ with $\mathbb P(U_i=\ell_i)=\pi_i$, $\mathbb P(U_i=u_i)=1-\pi_i$, mean $r_i=\pi_i\ell_i+(1-\pi_i)u_i$ and expected squared displacement $w_i=\mathbb E(U_i-q_i)^2$ (see the definition `IdentityTesting39_ExactRadius_Sec9Prior`). The costs are $T_q(r)=(r-q)^2/(r+q)$ and $\Phi_q(w)=w^2/(q^2+w)$.
--
--   Let $q$ be a probability vector, $\varepsilon>0$, $n\ge1$, $j\ge0$, and let $(\ell_i,u_i,\pi_i)$ be a prepared two-point family with $n\sum_iT_{q_i}(r_i)\le j$ and $n^2\sum_i\Phi_{q_i}(w_i)\le j$. Let $Z=\sum_iU_i$ be the total mass of the independent draw, $D$ its total deficit and $E=\sum_i(U_i-q_i)_+$ its total excess. Then the product law is a probability measure,
--
--   $$n\,\mathbb E(Z-1)^2\le\sqrt{2j}+4j,$$
--
--   and the bad event $G^c$, where $G=\{D\ge\varepsilon/2,\ E>0\}$, satisfies
--
--   $$\mathbb P(G^c)\le\frac{8(\sqrt{2j}+4j)}{\varepsilon^2}.$$
--
--   These bounds control the fluctuation of the total mass of the independent scalar construction, which must be removed by normalization.
-- source:
--   Zhijie Zheng, An Exact-Radius Convex Characterization of Discrete Identity Testing, STOC 2027 submission #39, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/39.pdf, §9.2, displays (16) and (17) (printed pp.12–13, PDF pp.13–14) and Appendix C.3

import Definitions.hex_58.hex_cf.Def_IdentityTesting39_ExactRadius_Sec9Prior

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace IdentityTesting39.ExactRadius

/-- §9.2, displays (16)–(17) (printed pp.12–13 / PDF pp.13–14): second-moment bound for the
total mass Z and the probability of the bad event Gᶜ. -/
theorem sec9_eq_16_17_bad_event {ι : Type} [Fintype ι] (q : ι → ℝ) (ε : ℝ)
    (ℓ u π : ι → ℝ) (n j : ℝ) (hq : ProbabilityVector q) (hprep : PreparedLaws q ε ℓ u π)
    (hε : 0 < ε) (hn : 1 ≤ n) (hj : 0 ≤ j)
    (hM : n * (∑ i, triangularCost (q i) (twoPointMean ℓ u π i)) ≤ j)
    (hC : n^2 * (∑ i, collisionCost (q i) (twoPointDisplacement q ℓ u π i)) ≤ j) :
    IsProbabilityMeasure (bernoulliProduct π) ∧
    n * (∫ s, (∑ i, twoPointDraw ℓ u s i - 1)^2 ∂bernoulliProduct π) ≤
      Real.sqrt (2*j) + 4*j ∧
    (bernoulliProduct π {s | ¬ GoodNormalization q ε (twoPointDraw ℓ u s)}).toReal ≤
      8 * (Real.sqrt (2*j) + 4*j) / ε^2 := by
  sorry

end IdentityTesting39.ExactRadius
