-- Prove2me | Theorems.hex_b3.hex_0d.Thm_SmoothAmbEq_Gaussian_lemma_D_1_gronwall_step
-- name    : SmoothAmbEq.Gaussian.lemma_D_1_gronwall_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:49:04.88923+00:00
-- url     : https://prove2.me/theorems/b30d495a-ee58-5f92-9fc3-c2daf5a84bc1
-- title:
--   Gronwall step in the proof of Lemma D.1: from the integral inequality to (D.1)
-- statement:
--   In the proof of Lemma D.1, the $p$-th moment $m(s)=\mathbf E\big[|X^{z,\pi}_s|^p\,\big|\,X^{z,\pi}_t=x,\ \beta^z_t=\beta\big]$ is first shown to satisfy an integral inequality of square-root type. A generalized Gronwall inequality (Willett 1965, Theorem 2) then turns it into the moment bound (D.1). This theorem is that last step, stated for an arbitrary function $m$.
--
--   Write $\zeta(T)=\sigma^2\sigma_0^2/(\sigma^2+T\sigma_0^2)$ for the terminal posterior variance and $B(\beta)=3\sigma_0^4\zeta(T)^{-2}\beta^2$.
--
--   **Claim.** Let $p\ge2$, $\varepsilon>0$ and $C_5>0$. There is $C'>0$ with the following property. Let $x,z,\beta\in\mathbb R$ and $t\le\tau\le t+T$, and let $m:[t,\tau]\to[0,\infty)$ be such that $\sqrt m$ is integrable and, for every $s\in[t,\tau]$,
--   $$m(s)\le C_5|x|^p+C_5(|z|^p+1)\,e^{\frac\varepsilon2z^2+B(\beta)}+C_5(|z|^p+1)\int_t^s\sqrt{m(u)}\,du .$$
--   Then, for every $s\in[t,\tau]$,
--   $$m(s)\le 2C_5|x|^p+C'\,e^{\varepsilon z^2+B(\beta)} .$$
--
--   The constant $C'$ (the paper's $C_{1,p,\varepsilon}$) depends only on $p,\varepsilon,C_5$ and the model, not on $x,z,\beta,t,\tau$ or $m$. Applied with $\tau<(t+h)\wedge T$, this gives Lemma D.1, which in turn controls the moment of $X$ in the proof of Proposition 5.2.
--
--   **Formalization Note** The time integral is an interval (Bochner) integral, and $m$ is an arbitrary real function. Its interpretation as a conditional moment plays no role in this step.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, Appendix D, proof of Lemma D.1 (p. 37-38): the last two displays, 'By the generalized Gronwall inequality in Willett (1965, Theorem 2), there exists C_{1,p,ε} > 0 such that ... ≤ 2C_{5,p}|x|^p + C_{1,p,ε}e^{εz²+3σ₀⁴ζ(T)⁻²β²}'

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model

open MeasureTheory Set Filter

namespace SmoothAmbEq.Gaussian

/-- Proof of Lemma D.1 (Appendix D), the Gronwall step: given `p ≥ 2`, `ε > 0` and `C₅ > 0`,
there is `C' > 0` such that whenever a nonnegative function `m` on `[t, τ]` with `τ - t ≤ T`
(in the paper: `m(s) = E[|X^{z,π}_s|^p | X_t = x, β^z_t = β]`) satisfies
`m(s) ≤ C₅|x|^p + C₅(|z|^p + 1) e^{(ε/2)z² + 3σ₀⁴ζ(T)⁻²β²} + C₅(|z|^p + 1) ∫_t^s √m(u) du`,
then `m(s) ≤ 2C₅|x|^p + C' e^{εz² + 3σ₀⁴ζ(T)⁻²β²}` on `[t, τ]`. -/
theorem lemma_D_1_gronwall_step (M : Model) (p ε C₅ : ℝ) (hp : 2 ≤ p) (hε : 0 < ε)
    (hC₅ : 0 < C₅) :
    ∃ C' > (0 : ℝ), ∀ x z β t τ : ℝ, t ≤ τ → τ ≤ t + M.T → ∀ m : ℝ → ℝ,
      (∀ s ∈ Icc t τ, 0 ≤ m s) → IntegrableOn (fun u => Real.sqrt (m u)) (Icc t τ) →
      (∀ s ∈ Icc t τ, m s ≤ C₅ * |x| ^ p
          + C₅ * (|z| ^ p + 1) * Real.exp (ε / 2 * z ^ 2 + 3 * M.σ₀ ^ 4 * (M.ζ M.T ^ 2)⁻¹ * β ^ 2)
          + C₅ * (|z| ^ p + 1) * ∫ u in t..s, Real.sqrt (m u)) →
      ∀ s ∈ Icc t τ, m s ≤ 2 * C₅ * |x| ^ p
          + C' * Real.exp (ε * z ^ 2 + 3 * M.σ₀ ^ 4 * (M.ζ M.T ^ 2)⁻¹ * β ^ 2) := by
  sorry

end SmoothAmbEq.Gaussian
