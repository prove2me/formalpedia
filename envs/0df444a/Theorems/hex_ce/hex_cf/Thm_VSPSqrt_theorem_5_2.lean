-- Prove2me | Theorems.hex_ce.hex_cf.Thm_VSPSqrt_theorem_5_2
-- name    : VSPSqrt.theorem_5_2
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T19:41:32.262875+00:00
-- url     : https://prove2.me/theorems/cecfb69d-5d84-54eb-9789-b55f15e63ba2
-- title:
--   Theorem 5.2 — decomposition into flats and sub-Gaussian bulks
-- statement:
--   Let $\rho$ be a probability density on $\mathbb R^n$ relative to $\gamma_n$ with $\rho\le e^a$ almost everywhere. There is a probability space $(\Omega',\pi)$ and, for each $\omega$, a subspace $E_\omega$, a point $y_\omega\in E_\omega$, and an $\mathrm{SG}(5)$ density $\varphi_\omega$ on $E_\omega^\perp$ with $\varphi_\omega\le e^{\sigma_\omega}$, such that:
--
--   1. **Measurable mixture.** For every measurable $S$, $\omega\mapsto(\delta^{E_\omega}_{y_\omega}\otimes\varphi_\omega\gamma_{E_\omega^\perp})(S)$ is measurable, and
--   $$\rho\gamma_n(S)=\int\bigl(\delta^{E_\omega}_{y_\omega}\otimes\varphi_\omega\gamma_{E_\omega^\perp}\bigr)(S)\,d\pi(\omega).$$
--   2. **Cost bounds.** The cost $c_\omega=\sigma_\omega+|y_\omega|^2+\dim E_\omega$ is measurable, and for all $t\ge0$ and $u\ge1$,
--   $$\mathbb E_\pi e^{c_\omega/8}\le e^{a/2},\qquad \pi(c_\omega>4a+8t)\le e^{-t},\qquad \|c_\omega\|_{L^u(\pi)}\le4a+8u .$$
--
--   This decomposition is applied to the conditional law of $Y$ in each rectangle in the proof of Theorem 3.1.
--
--   **Formalization Note.** The paper's cost uses $\log\sup\varphi_\omega$. Here $\sigma_\omega$ is any a.e. upper bound for $\log\varphi_\omega$, which is at least $\log\operatorname{ess\,sup}\varphi_\omega$. The conclusion with $\sigma_\omega$ therefore implies the paper's.
-- source:
--   C. Wang, "Tight Bounds on the Randomized Communication Complexity of Vector-in-Subspace", arXiv:2610.30052 (2026), https://arxiv.org/abs/2610.30052, Section 5, Theorem 5.2, eq. (5.2), p. 16

import Mathlib
import Definitions.hex_46.hex_06.Def_VSPSqrt_Component

open MeasureTheory ProbabilityTheory Complex

namespace VSPSqrt
theorem theorem_5_2 (n : ℕ) (ρ : Vec n → ℝ) (a : ℝ) (hρm : Measurable ρ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∫ x, ρ x ∂(gaussVec n) = 1)
    (hρa : ∀ᵐ x ∂(gaussVec n), ρ x ≤ Real.exp a) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (π : Measure Ω') (E : Ω' → Submodule ℝ (Vec n))
      (y : Ω' → Vec n) (φ : Ω' → Vec n → ℝ) (σ : Ω' → ℝ),
      IsProbabilityMeasure π ∧
      (∀ ω, y ω ∈ E ω ∧ IsSGDensityOn (E ω)ᗮ (φ ω) (σ ω) 5) ∧
      (∀ S : Set (Vec n), MeasurableSet S →
        Measurable (fun ω => componentLaw (E ω) (y ω) (φ ω) S)) ∧
      (∀ S : Set (Vec n), MeasurableSet S →
        (gaussVec n).withDensity (fun x => ENNReal.ofReal (ρ x)) S =
          ∫⁻ ω, componentLaw (E ω) (y ω) (φ ω) S ∂π) ∧
      Measurable (fun ω => σ ω + ‖y ω‖ ^ 2 + (Module.finrank ℝ (E ω) : ℝ)) ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp ((σ ω + ‖y ω‖ ^ 2 + (Module.finrank ℝ (E ω) : ℝ)) / 8)) ∂π ≤
        ENNReal.ofReal (Real.exp (a / 2)) ∧
      (∀ t : ℝ, 0 ≤ t →
        π {ω | 4 * a + 8 * t < σ ω + ‖y ω‖ ^ 2 + (Module.finrank ℝ (E ω) : ℝ)} ≤
          ENNReal.ofReal (Real.exp (-t))) ∧
      ∀ u : ℝ, 1 ≤ u →
        eLpNorm (fun ω => σ ω + ‖y ω‖ ^ 2 + (Module.finrank ℝ (E ω) : ℝ)) (ENNReal.ofReal u) π ≤
          ENNReal.ofReal (4 * a + 8 * u) := by sorry
end VSPSqrt
