-- Prove2me | Theorems.hex_98.hex_07.Thm_IdentityTesting39_ExactRadius_sec9_eq_15_strict_event
-- name    : IdentityTesting39.ExactRadius.sec9_eq_15_strict_event
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:40:06.840709+00:00
-- url     : https://prove2.me/theorems/9807ed1d-0db8-5cba-b61e-14b33fbf422a
-- title:
--   The strict deficit event has probability at least $1/152$ (display (15))
-- statement:
--   Throughout, $q$ is a reference vector on a finite label set $\iota$, and a prepared two-point family $(\ell_i,u_i,\pi_i)$ describes independent scalar laws $U_i$ with $\mathbb P(U_i=\ell_i)=\pi_i$, $\mathbb P(U_i=u_i)=1-\pi_i$, mean $r_i=\pi_i\ell_i+(1-\pi_i)u_i$ and expected squared displacement $w_i=\mathbb E(U_i-q_i)^2$ (see the definition `IdentityTesting39_ExactRadius_Sec9Prior`). The costs are $T_q(r)=(r-q)^2/(r+q)$ and $\Phi_q(w)=w^2/(q^2+w)$.
--
--   Let $(\ell_i,u_i,\pi_i)$ be a prepared two-point family with total deficit $\sum_i\pi_i(q_i-\ell_i)=\varepsilon$, and suppose the deficit is not deterministic: some coordinate has $\ell_i<q_i$ and $\pi_i<1$. Let $D=\sum_i(q_i-U_i)_+$ be the total deficit of the independent draw. Then
--
--   $$\mathbb P(D>\varepsilon)\ge\gamma=\frac1{152}.$$
--
--   Each coordinate deficit is $(q_i-\ell_i)$ times a Bernoulli variable of success probability $\pi_i\ge1/2$, so $D$ is a positive weighted Bernoulli sum with mean $\varepsilon$; this is the strict anticoncentration input that gives the prior constant mass strictly beyond the radius.
-- source:
--   Zhijie Zheng, An Exact-Radius Convex Characterization of Discrete Identity Testing, STOC 2027 submission #39, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/39.pdf, §9.1, display (15) (printed p.12, PDF p.13), via Lemma 8.1

import Definitions.hex_58.hex_cf.Def_IdentityTesting39_ExactRadius_Sec9Prior

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace IdentityTesting39.ExactRadius

/-- §9.1, display (15) (printed p.12 / PDF p.13): the deficit exceeds ε strictly with
probability at least γ = 1/152 when it is not deterministic. -/
theorem sec9_eq_15_strict_event {ι : Type} [Fintype ι] (q : ι → ℝ) (ε : ℝ)
    (ℓ u π : ι → ℝ) (hprep : PreparedLaws q ε ℓ u π)
    (hnondeg : ∃ i, ℓ i < q i ∧ π i < 1) :
    ENNReal.ofReal (1/152 : ℝ) ≤
      bernoulliProduct π {s | ε < totalDeficit q (twoPointDraw ℓ u s)} := by
  sorry

end IdentityTesting39.ExactRadius
