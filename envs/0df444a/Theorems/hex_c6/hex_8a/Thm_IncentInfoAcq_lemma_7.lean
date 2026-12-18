-- Prove2me | Theorems.hex_c6.hex_8a.Thm_IncentInfoAcq_lemma_7
-- name    : IncentInfoAcq.lemma_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:20.709872+00:00
-- url     : https://prove2.me/theorems/c68a738a-e758-5cbb-ba23-9843451f0ca8
-- title:
--   Lemma 7 — $\varphi(\lambda'x_2)/\varphi(\lambda'x_1)\ge\varphi(x_2)/\varphi(x_1)$ for $\eta^{-1}(1)<x_1<x_2$ (corrected: $-1\le\lambda'<1$)
-- statement:
--   Suppose $\varphi$ satisfies increasing elasticity above 1 and $\eta^{-1}(1) < x_1 < x_2$. Then for all $\lambda' \in [-1, 1)$
--   $$\frac{\varphi(\lambda' x_2)}{\varphi(\lambda' x_1)} \ge \frac{\varphi(x_2)}{\varphi(x_1)},$$
--   stated cross-multiplied: $\varphi(x_2)\varphi(\lambda' x_1) \le \varphi(\lambda' x_2)\varphi(x_1)$.
--
--   Differences from the source:
--   - correction: for all λ′ < 1 → for all λ′ with −1 ≤ λ′ < 1; reason: for λ′ < −1 the inequality fails: ϕ is even, so ϕ(λ′x) = ϕ(|λ′|x) with |λ′| > 1, where the comparison reverses (Gaussian ϕ, η⁻¹(1) = 1, x1 = 2, x2 = 3, λ′ = −2: e^{−10} ≥ e^{−5/2} is false); the proof integrates over ln λ′ (p. 44), and for −1 ≤ λ′ ≤ 0 the claim holds by symmetry (λ′ = 0 by monotonicity of ϕ)
--   - encoding: ϕ(λ′x2)/ϕ(λ′x1) ≥ ϕ(x2)/ϕ(x1) → ϕ(x2) ϕ(λ′x1) ≤ ϕ(λ′x2) ϕ(x1); reason: equal to the printed inequality whenever its ratios are defined; avoids division by ϕ(x1) = 0 beyond a bounded support
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, Lemma 7, Appendix C, p. 43; proof p. 44

import Mathlib
import Definitions.hex_2b.hex_8f.Def_IncentInfoAcq_SignalDensity
import Definitions.hex_58.hex_7d.Def_IncentInfoAcq_Elasticity

namespace IncentInfoAcq

/-- **Lemma 7** (arXiv:2410.13978v5, Appendix C, p. 43; proof p. 44; corrected: `−1 ≤ λ′ < 1`).
Suppose `ϕ` satisfies increasing elasticity above 1 and `η⁻¹(1) < x₁ < x₂`. Then
`ϕ(λ′x₂)/ϕ(λ′x₁) ≥ ϕ(x₂)/ϕ(x₁)` for all `λ′ ∈ [−1, 1)`.

**Formalization Note** Stated cross-multiplied, `ϕ(x₂) ϕ(λ′x₁) ≤ ϕ(λ′x₂) ϕ(x₁)`, which is the printed
inequality whenever its ratios are defined. The printed range "all `λ′ < 1`" includes
`λ′ < −1`, where the inequality fails (for the Gaussian `ϕ`, `x₁ = 2`, `x₂ = 3`, `λ′ = −2`: `e^{−10}`
versus `e^{−5/2}`); on `[−1, 0]` it holds by symmetry of `ϕ`. -/
theorem lemma_7 (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (hIEA : IncreasingElasticityAbove ϕ 1)
    (x1 x2 : ℝ) (h1 : etaInv ϕ 1 < x1) (h12 : x1 < x2) (l' : ℝ) (hl0 : -1 ≤ l') (hl1 : l' < 1) :
    ϕ x2 * ϕ (l' * x1) ≤ ϕ (l' * x2) * ϕ x1 := by sorry

end IncentInfoAcq
