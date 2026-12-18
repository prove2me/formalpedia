-- Prove2me | Theorems.hex_50.hex_f2.Thm_CarbonPricingTraffic_lemma_5_2_load_exchange
-- name    : CarbonPricingTraffic.lemma_5_2_load_exchange
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:20:11.546159+00:00
-- url     : https://prove2.me/theorems/50f2f5de-09ed-5d89-8ad8-aa22b0140582
-- title:
--   Lemma 5.2 (proof of (11)): shifting load to an earlier segment decreases the objective
-- statement:
--   Consider two segments $k<\ell$ of a piecewise affine edge cost with segment potentials
--   $$
--   q_k(y)=\frac{a_k}2y^2+b_ky,\qquad q_\ell(y)=\frac{a_\ell}2y^2+b_\ell y\qquad(a_k,a_\ell\ge0),
--   $$
--   so that $q_k'(y)=b_k+a_ky$ and $q_\ell'(y)=b_\ell+a_\ell y$. Let $y_k<u_k$ (segment $k$ is not full) and $y_\ell>0$ (segment $\ell$ carries load), and suppose
--   $$
--   q_k'(y_k)<q_\ell'(y_\ell).
--   $$
--   Moving $\varepsilon$ units of load from segment $\ell$ to segment $k$ changes $q_k(y_k)+q_\ell(y_\ell)$ by exactly
--   $$
--   \varepsilon\bigl(q_k'(y_k)-q_\ell'(y_\ell)\bigr)+\varepsilon^2\,\frac{a_k+a_\ell}2 ,
--   $$
--   and there is an admissible $\varepsilon$, with $0<\varepsilon\le u_k-y_k$ and $\varepsilon\le y_\ell$, for which this change is strictly negative.
--
--   This is the exchange step in the proof of (11) in Lemma 5.2. Continuity and strict increase of $c^\lambda_e$ give $(q^\lambda_{e,k})'(y_{e,k})<(q^\lambda_{e,\ell})'(y_{e,\ell})$. Moving a small amount of load to the earlier segment then strictly decreases the objective, so in every minimizer the earlier segments are full before a later segment carries load.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Lemma 5.2, p. 28 (proof of (11): 'moving a sufficiently small amount of load from segment ℓ to segment k strictly decreases the objective')

import Mathlib

namespace CarbonPricingTraffic

/-- **Load exchange in the proof of (11)** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, p. 28). Let `q_k(y) = (a_k/2) y² + b_k y` and
`q_ℓ(y) = (a_ℓ/2) y² + b_ℓ y` with `a_k, a_ℓ ≥ 0`, and suppose the marginal costs satisfy
`q_k'(y_k) = b_k + a_k y_k < b_ℓ + a_ℓ y_ℓ = q_ℓ'(y_ℓ)`, while `y_k < u_k` and `y_ℓ > 0`.
Moving `ε` units of load from segment `ℓ` to segment `k` changes the objective by
`ε (q_k'(y_k) - q_ℓ'(y_ℓ)) + ε² (a_k + a_ℓ)/2`, and for some `ε` with `0 < ε ≤ u_k - y_k` and
`ε ≤ y_ℓ` this change is strictly negative. -/
theorem lemma_5_2_load_exchange (ak bk al bl yk yl uk : ℝ) (hak : 0 ≤ ak) (hal : 0 ≤ al)
    (hmarg : bk + ak * yk < bl + al * yl) (hyk : yk < uk) (hyl : 0 < yl) :
    (∀ ε : ℝ, (ak / 2 * (yk + ε) ^ 2 + bk * (yk + ε)) + (al / 2 * (yl - ε) ^ 2 + bl * (yl - ε)) -
        ((ak / 2 * yk ^ 2 + bk * yk) + (al / 2 * yl ^ 2 + bl * yl)) =
      ε * ((bk + ak * yk) - (bl + al * yl)) + ε ^ 2 * (ak + al) / 2) ∧
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ uk - yk ∧ ε ≤ yl ∧
      (ak / 2 * (yk + ε) ^ 2 + bk * (yk + ε)) + (al / 2 * (yl - ε) ^ 2 + bl * (yl - ε)) <
        (ak / 2 * yk ^ 2 + bk * yk) + (al / 2 * yl ^ 2 + bl * yl) := by sorry

end CarbonPricingTraffic
