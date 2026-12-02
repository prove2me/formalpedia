-- Prove2me | Theorems.hex_5e.hex_6a.Thm_SmoothAmbEq_Gaussian_betaZ_hasLaw
-- name    : SmoothAmbEq.Gaussian.betaZ_hasLaw
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:56:42.764658+00:00
-- url     : https://prove2.me/theorems/5e6abb9c-fc1e-547b-92c9-5a0135c4fe28
-- title:
--   Law of the posterior-mean process: β^z_s is Gaussian
-- statement:
--   Let $W$ be a standard Brownian motion, $\sigma,\sigma_0>0$, $\zeta(s)=\sigma^2\sigma_0^2/(\sigma^2+s\sigma_0^2)$, and let $\beta^z$ be the posterior-mean process of the inside system started at $\beta^z_t=\beta$, given explicitly by (C.1):
--   $$\beta^z_s=\zeta(s)\Big[\zeta(t)^{-1}\beta+z\sigma^{-2}(s-t)+\sigma^{-1}(W_s-W_t)\Big],\qquad s\ge t\ge0.$$
--
--   **Claim.** For $0\le t\le s$, the random variable $\beta^z_s$ is Gaussian:
--   $$\beta^z_s\sim N\Big(\zeta(s)\big[\zeta(t)^{-1}\beta+z\sigma^{-2}(s-t)\big],\ \zeta(s)^2\sigma^{-2}(s-t)\Big).$$
--
--   With $t=0$ and $\beta=\beta_0$ (so that $\zeta(0)=\sigma_0^2$) this is the statement $\beta^z_t\sim N\big(\zeta(t)(\sigma_0^{-2}\beta_0+z\sigma^{-2}t),\ \zeta^2(t)\sigma^{-2}t\big)$ used in the proof of Lemma C.3 to verify Novikov's condition: it allows Gaussian moment-generating-function bounds (Lemma C.2) to be applied to $e^{\epsilon(\beta^z_t)^2}$.
--
--   **Formalization Note** The law is expressed with `HasLaw` and Mathlib's `gaussianReal`, whose variance is a nonnegative real number.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, Appendix C (Some Results on β^z), explicit solution (C.1) and proof of Lemma C.3 (the display β^z_t ~ N(ζ(t)(σ₀⁻²β₀ + zσ⁻²t), ζ²(t)σ⁻²t))

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace SmoothAmbEq.Gaussian

/-- Law of `β^z_s` (Appendix C, proof of Lemma C.3,: "By (C.1), `β^z_t ∼ N(ζ(t)(σ₀⁻²β₀ +
zσ⁻²t), ζ²(t)σ⁻²t)`"), in the general form with start `β^z_t = β`: for `0 ≤ t ≤ s`,
`β^z_s ∼ N(ζ(s)(β/ζ(t) + zσ⁻²(s - t)), ζ(s)²σ⁻²(s - t))`. -/
theorem betaZ_hasLaw (M : Model) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (z β : ℝ) {t s : ℝ}
    (ht : 0 ≤ t) (hts : t ≤ s) :
    HasLaw (betaZ M W z t β s)
      (gaussianReal (M.ζ s * (β / M.ζ t + z * (s - t) / M.σ ^ 2))
        (M.ζ s ^ 2 * (s - t) / M.σ ^ 2).toNNReal) P := by
  sorry

end SmoothAmbEq.Gaussian
