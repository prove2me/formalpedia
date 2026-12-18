-- Prove2me | Theorems.hex_5c.hex_a8.Thm_SFTvsICL_proposition_g_2
-- name    : SFTvsICL.proposition_g_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:59.547166+00:00
-- url     : https://prove2.me/theorems/5ca830cf-970b-515a-89d4-e4a305ae4cba
-- title:
--   Proposition G.2 — second derivative of (ax^α + b)/(cx^α + d)² and a sufficient condition for strict convexity
-- statement:
--   Fix $a,b,c,d>0$ and $0<\alpha\le1$, let $f(x)=(ax^\alpha+b)/(cx^\alpha+d)^2$ for $x\ge0$, and write $t=x^\alpha$.
--   1. For every $x>0$, $f''(x)=\alpha x^{\alpha-2}(ct+d)^{-4}Q(t)$, where
--   $$Q(t)=ac^2(\alpha+1)t^2+2c\big((2\alpha+1)bc-2a\alpha d\big)t+(\alpha-1)d(ad-2bc).$$
--   2. If $ad/(bc)\le\min\{2,(2\alpha+1)/(2\alpha)\}$, then $f$ is strictly convex on $[0,\infty)$.
--
--   Differences from the source:
--   - encoding: f''(x) = … → HasDerivAt (deriv f) (α x^{α−2}(ct + d)^{−4}Q(t)) x for x > 0; reason: asserts that the second derivative exists and has the printed value (no junk deriv value)
--   - reading: 'strict convexity of f' (f defined for x ≥ 0) → StrictConvexOn ℝ [0, ∞) f; reason: f is defined on x ≥ 0
-- source:
--   Fengzhuo Zhang, Zhuoran Yang and Dirk Bergemann, Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium Analysis of LLM Personalization under Congestion, arXiv:2607.14371v1, Proposition G.2, p. 75

import Mathlib

namespace SFTvsICL

open Set

/-- **Proposition G.2** (arXiv:2607.14371v1, pp. 75–76). Fix `a, b, c, d > 0` and `0 < α ≤ 1`, and
let `f(x) = (a x^α + b)/(c x^α + d)²` for `x ≥ 0`, `t = x^α`. Then for every `x > 0`,
`f''(x) = α x^{α−2} (ct + d)^{−4} Q(t)` (G.8) with
`Q(t) = ac²(α + 1)t² + 2c((2α + 1)bc − 2aαd)t + (α − 1)d(ad − 2bc)` (G.9); and if
`ad/(bc) ≤ min{2, (2α + 1)/(2α)}`, then `f` is strictly convex (on `[0, ∞)`). -/
theorem proposition_g_2 (a b c d α : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hα : 0 < α) (hα1 : α ≤ 1) :
    let f : ℝ → ℝ := fun x => (a * x ^ α + b) / (c * x ^ α + d) ^ 2
    let Q : ℝ → ℝ := fun t => a * c ^ 2 * (α + 1) * t ^ 2 +
      2 * c * ((2 * α + 1) * b * c - 2 * a * α * d) * t + (α - 1) * d * (a * d - 2 * b * c)
    (∀ x : ℝ, 0 < x →
      HasDerivAt (deriv f) (α * x ^ (α - 2) / (c * x ^ α + d) ^ 4 * Q (x ^ α)) x) ∧
    (a * d / (b * c) ≤ min 2 ((2 * α + 1) / (2 * α)) → StrictConvexOn ℝ (Ici 0) f) := by sorry

end SFTvsICL
