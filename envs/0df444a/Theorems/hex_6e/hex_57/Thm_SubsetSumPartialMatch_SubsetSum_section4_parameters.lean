-- Prove2me | Theorems.hex_6e.hex_57.Thm_SubsetSumPartialMatch_SubsetSum_section4_parameters
-- name    : SubsetSumPartialMatch.SubsetSum.section4_parameters
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:22:44.295926+00:00
-- url     : https://prove2.me/theorems/6e5767eb-52cf-4436-b6e9-adea11561a13
-- title:
--   Section 4 — parameters $a,b$ and a pair $(l,r)$ with $l+r<1/2-1/25000$
-- statement:
--   This is the numerical part of the proof of Theorem 4.1.
--
--   Write $h(u,v)=u\log_2u-v\log_2v-(u-v)\log_2(u-v)$, $h(t)=h(1,t)$, and for parameters $a,b$ put
--   $$\kappa=h(b)-h(\tfrac12,2a)-h(\tfrac12,1-b-2a),$$
--   $$V_L(\mu,\theta)=\kappa+h(1-b,\mu)+h(2\mu,\theta)-4\mu,\qquad V_R(\mu,\theta)=b-\tfrac12+2a+h(a,\mu-a)+h(\mu,\theta-\mu),$$
--   and
--   $$V(\tau)=\max_{a\le\mu\le2a,\ \mu\le\theta\le2\mu}\bigl(\tau V_L(\mu,\theta)+(1-\tau)V_R(\mu,\theta)\bigr).$$
--
--   There exist real numbers $a,b,l,r$ such that
--   1. $a>0$ and $4a\le1-b\le\tfrac12$;
--   2. $\kappa>4a$;
--   3. for every $\tau\in[0,1]$,
--   $$\min\Bigl\{V(\tau),\ \tau,\ \frac{1-\tau}{2}\Bigr\}\le\tau l+(1-\tau)r;$$
--   4. $l+r<\tfrac12-\tfrac1{25000}$.
--
--   In the source, $a\approx0.000379549$, $b\approx0.990945$, and $(l,r)$ is the line through $(\tau_-,\tau_-)$ and $(\tau_+,(1-\tau_+)/2)$; then $\xi=\tfrac14-\tfrac{l+r}2\approx0.0000200352>\tfrac1{50000}$. Items 1–2 are the hypotheses of Theorem 3.8 and Corollary 3.9, item 3 is the hypothesis of Corollary 3.9 on $(l,r)$, and item 4 is what Theorem 2.2 needs to reach the exponent $\tfrac12-\tfrac1{450000}$.
--
--   **Formalization Note** $V$ is the definition `volumeEnvelope` (a supremum over the compact color domain). The parameters are existentially quantified, so any rational approximation of the source's values that keeps the inequalities may be used.
-- source:
--   B. Li, L. Ye, Subset Sum via Partial Match, STOC 2027 submission #24, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/24.pdf, Section 4 (pp. 28–30): parameters a, b, the values V(0), V(1/2), V(1), the choice of (l, r) via τ−, τ+, and Table 1 (ξ = 0.0000200352… > 1/50000).

import Mathlib
import Definitions.hex_e7.hex_d5.Def_SubsetSumPartialMatch_SubsetSum_Entropy

namespace SubsetSumPartialMatch.SubsetSum

/-- Section 4 (pp. 28–30), the numerical part of the proof of Theorem 4.1. There are parameters
`a, b` satisfying the hypotheses of Theorem 3.8 and Corollary 3.9 (`a > 0`, `4a ≤ 1 - b ≤ 1/2`,
`κ > 4a`) and a pair `(l, r)` whose line `t l + (1 - t) r` lies above
`min {V(t), t, (1 - t)/2}` on `[0, 1]`, with `l + r < 1/2 - 1/25000`, i.e. `ξ > 1/50000`. -/
theorem section4_parameters :
    ∃ a b l r : ℝ, 0 < a ∧ 4 * a ≤ 1 - b ∧ 1 - b ≤ 1 / 2 ∧ 4 * a < kappa a b ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        min (volumeEnvelope a b t) (min t ((1 - t) / 2)) ≤ t * l + (1 - t) * r) ∧
      l + r < 1 / 2 - 1 / 25000 := by sorry

end SubsetSumPartialMatch.SubsetSum
