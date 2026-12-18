-- Prove2me | Theorems.hex_b4.hex_19.Thm_KIIDEdgeMatch_claim_3_5
-- name    : KIIDEdgeMatch.claim_3_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:41:32.020483+00:00
-- url     : https://prove2.me/theorems/b4198434-1c52-5c77-86bc-520e4b451979
-- title:
--   Claim 3.5 — (c₁ − x)·ln((c₁ − x)/(c₂ + x)) is convex on (0, c₁)
-- statement:
--   **Claim 3.5.** For any constants $c_1>0$ and $c_2>0$, the function $f(x) = (c_1-x)\ln\frac{c_1-x}{c_2+x}$ is convex in $x\in(0,c_1)$.
--
--   Differences from the source: none.
-- source:
--   Yilong Feng, Haolong Li, Xiaowei Wu, Online Matching with KIID Edge Arrivals, arXiv:2606.16537v1, Claim 3.5, p. 13 (PDF 14)

import Mathlib

namespace KIIDEdgeMatch

open Classical

/-- **Claim 3.5** (arXiv:2606.16537v1, p. 13, PDF 14): for any constants `c₁ > 0` and `c₂ > 0`, the
function `f(x) = (c₁ − x) · ln((c₁ − x)/(c₂ + x))` is convex in `x ∈ (0, c₁)`. -/
theorem claim_3_5 (c₁ c₂ : ℝ) (h₁ : 0 < c₁) (h₂ : 0 < c₂) :
    ConvexOn ℝ (Set.Ioo 0 c₁) fun x => (c₁ - x) * Real.log ((c₁ - x) / (c₂ + x)) := by sorry

end KIIDEdgeMatch
