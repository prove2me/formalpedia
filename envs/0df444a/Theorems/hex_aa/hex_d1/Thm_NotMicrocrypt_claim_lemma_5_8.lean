-- Prove2me | Theorems.hex_aa.hex_d1.Thm_NotMicrocrypt_claim_lemma_5_8
-- name    : NotMicrocrypt.claim_lemma_5_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:55.681122+00:00
-- url     : https://prove2.me/theorems/aad1d496-7d8f-5e50-9456-4bd10ce0737e
-- title:
--   Claim (proof of Lemma 5.8) — $H^2(Q_\vartheta,Q_\omega)\ge(1-\cos(\vartheta-\omega))/4$
-- statement:
--   Let $Q_\vartheta(\alpha,\sigma)=(1+\sigma\cos(\vartheta+\alpha))/4$ for $\alpha\in\{0,\pi/2\}$ and $\sigma\in\{-1,1\}$, as in (32). Then for all real $\vartheta,\omega$:
--   $$H^2(Q_\vartheta,Q_\omega)\ge\frac{1-\cos(\vartheta-\omega)}4.\qquad(33)$$
--
--   Differences from the source:
--   - encoding: outcomes (α, σ, x, y) ∈ {0, π/2} × {−1, 1} × X × X → (a, s, x, y) ∈ Bool × Bool × X × X with α = alphaOf a, σ = sigmaOf s; reason: Lean convention; same outcomes
-- source:
--   Gulati, Khurana, Tomer, How Not to Build Microcrypt, arXiv:2609.30253v1, Claim (proof of Lemma 5.8), p. 23

import Mathlib
import Definitions.hex_21.hex_86.Def_NotMicrocrypt_SwapMeas

open scoped BigOperators Matrix ComplexOrder

namespace NotMicrocrypt

/-- **Claim (in the proof of Lemma 5.8)**, arXiv:2609.30253v1, p. 23. With
`Q_ϑ(α, σ) := (1 + σ cos(ϑ + α))/4` for `α ∈ {0, π/2}`, `σ ∈ {−1, 1}` (32): for all `ϑ, ω`,
`H²(Q_ϑ, Q_ω) ≥ (1 − cos(ϑ − ω))/4` (33). -/
theorem claim_lemma_5_8 (ϑ ω : ℝ) :
    hell (Qang ϑ) (Qang ω) ^ 2 ≥ (1 - Real.cos (ϑ - ω)) / 4 := by sorry

end NotMicrocrypt
