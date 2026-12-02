-- Prove2me | Theorems.hex_59.hex_50.Thm_SmoothAmbEq_Gaussian_eq_C_6
-- name    : SmoothAmbEq.Gaussian.eq_C_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:13:12.061161+00:00
-- url     : https://prove2.me/theorems/5950b298-9803-541f-b4f9-c7a8eec97f34
-- title:
--   Exponential moment of (β^z_s)²: the Gaussian estimate (C.6) behind (C.4)
-- statement:
--   Let $W$ be a standard Brownian motion, $\sigma,\sigma_0>0$, $\zeta(s)=\sigma^2\sigma_0^2/(\sigma^2+s\sigma_0^2)$, and let $\beta^z$ be given by (C.1) with $\beta^z_t=\beta$. Let $C\ge0$ and $0\le t\le s$ with $6C\sigma_0^4\sigma^{-2}(s-t)<1$. Then
--   $$\mathbf E\Big[e^{C(\beta^z_s)^2}\,\Big|\,\beta^z_t=\beta\Big]\le\exp\Big\{3C\sigma_0^4\big[\zeta(t)^{-2}\beta^2+z^2\sigma^{-4}(s-t)^2\big]\Big\}\,\big(1-6C\sigma_0^4\sigma^{-2}(s-t)\big)^{-1/2}.$$
--
--   This is display (C.6) in the proof of the bound (C.4) of Lemma C.1. With $s-t$ small it yields the exponential-moment bound (C.4),
--   $$\sup_{s\in[t,(t+h)\wedge T)}\mathbf E\big[e^{C(\beta^z_s)^2}\mid\beta^z_t=\beta\big]\le\sqrt2\,e^{\epsilon z^2+3C\sigma_0^4\zeta(T)^{-2}\beta^2},$$
--   which controls the moments of the admissible strategies and of the generator along the inside system.
--
--   **Formalization Note** The process starts from the deterministic value $\beta^z_t=\beta$, so the conditional expectation is an ordinary expectation. It is written as a lower Lebesgue integral, and $(\cdot)^{-1/2}$ is written as $1/\sqrt{\cdot}$.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, Appendix C (Some Results on β^z), proof of Lemma C.1, display (C.6) (label equ:cbeta) obtained from (C.2) and Lemma C.2

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace SmoothAmbEq.Gaussian

/-- Display (C.6) in the proof of Lemma C.1 (Appendix C), the estimate behind (C.4): for `C ≥ 0`,
`0 ≤ t ≤ s` with `6Cσ₀⁴σ⁻²(s - t) < 1`,
`E[exp{C(β^z_s)²} | β^z_t = β] ≤ exp{3Cσ₀⁴[ζ(t)⁻²β² + z²σ⁻⁴(s - t)²]} (1 - 6Cσ₀⁴σ⁻²(s - t))^{-1/2}`. -/
theorem eq_C_6 (M : Model) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (z β C : ℝ)
    (hC : 0 ≤ C) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s)
    (hsmall : 6 * C * M.σ₀ ^ 4 * (M.σ ^ 2)⁻¹ * (s - t) < 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (C * betaZ M W z t β s ω ^ 2)) ∂P ≤
      ENNReal.ofReal (Real.exp (3 * C * M.σ₀ ^ 4 * ((M.ζ t ^ 2)⁻¹ * β ^ 2
          + z ^ 2 * (M.σ ^ 4)⁻¹ * (s - t) ^ 2))
        * (1 / Real.sqrt (1 - 6 * C * M.σ₀ ^ 4 * (M.σ ^ 2)⁻¹ * (s - t)))) := by
  sorry

end SmoothAmbEq.Gaussian
