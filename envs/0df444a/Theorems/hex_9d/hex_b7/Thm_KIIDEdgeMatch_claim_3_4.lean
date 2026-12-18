-- Prove2me | Theorems.hex_9d.hex_b7.Thm_KIIDEdgeMatch_claim_3_4
-- name    : KIIDEdgeMatch.claim_3_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:41:14.601033+00:00
-- url     : https://prove2.me/theorems/9db7371c-83a1-52f8-8ffe-823ff94f4e2f
-- title:
--   Claim 3.4 — Σ(1 − e^{−d_i}) ≤ ℓ(1 − e^{−(1/ℓ)Σ d_i})
-- statement:
--   **Claim 3.4.** For non-negative $d_1,\dots,d_\ell$, $\sum_{i=1}^{\ell}(1-e^{-d_i}) \le \ell\cdot\big(1-e^{-\frac1\ell\sum_{i=1}^\ell d_i}\big)$.
--
--   Differences from the source:
--   - generalization: non-negative integers d_1, …, d_ℓ → non-negative reals d : Fin ℓ → ℝ; reason: the proof is concavity of 1 − e^{−x}, valid for reals; integers are a special case
--   - generalization: a list d_1, …, d_ℓ (ℓ ≥ 1) → any ℓ : ℕ, including ℓ = 0 where both sides are 0; reason: the case ℓ ≥ 1 is the source's
-- source:
--   Yilong Feng, Haolong Li, Xiaowei Wu, Online Matching with KIID Edge Arrivals, arXiv:2606.16537v1, Claim 3.4, p. 13 (PDF 14)

import Mathlib

namespace KIIDEdgeMatch

open Classical

/-- **Claim 3.4** (arXiv:2606.16537v1, p. 13, PDF 14), for non-negative reals: for any
`d₁, …, d_ℓ ≥ 0`, `Σ_{i=1}^{ℓ} (1 − e^{−d_i}) ≤ ℓ · (1 − e^{−(1/ℓ) Σ_{i=1}^{ℓ} d_i})`. -/
theorem claim_3_4 (ℓ : ℕ) (d : Fin ℓ → ℝ) (hd : ∀ i, 0 ≤ d i) :
    ∑ i, (1 - Real.exp (-d i)) ≤ (ℓ : ℝ) * (1 - Real.exp (-((1 / (ℓ : ℝ)) * ∑ i, d i))) := by sorry

end KIIDEdgeMatch
