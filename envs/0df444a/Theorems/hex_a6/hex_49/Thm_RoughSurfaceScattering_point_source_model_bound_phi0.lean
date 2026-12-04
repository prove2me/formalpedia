-- Prove2me | Theorems.hex_a6.hex_49.Thm_RoughSurfaceScattering_point_source_model_bound_phi0
-- name    : RoughSurfaceScattering.point_source_model_bound_phi0
-- status  : Open
-- author  : @もち
-- created : 2026-12-03T14:38:56.452152+00:00
-- url     : https://prove2.me/theorems/a649f5d0-6ac5-5b16-ac32-4599ed122eed
-- title:
--   Model TSP solution for the localised point source, compared with the Laplace kernel
-- statement:
--   Let the scatterer $(\Gamma,k_-,k_+,\mu)$ satisfy the conditions of Theorem 4.3, $f\in BC^{1,1}\cap C^{2,\lambda}$, $x_0=(s_0,f(s_0))$, and $x_j=x_0-\frac\delta jn(x_0)$. There is $\delta_0>0$ such that for $0<\delta<\delta_0$ and every bounded $C^{2,\lambda}$ domain $D_0$ with $B_{2\delta}(x_0)\cap D^-\subseteq D_0\subseteq D^-$ the following holds. There are a cutoff $\chi\in C_c^\infty(\mathbb R^2)$ with $\chi=1$ on $B_1(x_0)$, solutions $(w_{1,j},w_{2,j})$ of the TSP with data $\big((\mu^{-1}-1)\chi\,\Phi_{k_+}(\cdot,x_j)|_\Gamma,\,0\big)$, and a constant $C$ with
--   $$\Big\|w_{2,j}-\frac{\mu-1}{\mu(\mu+1)}\,\Phi_0(\cdot,x_j)\Big\|_{H^1(D_0)}\le C\qquad(j\ge1).$$
--   *Proof (paper).* The proof of Theorem 5.2 has five steps.
--   1. Write $w_{2,j}=\mu^{-1}(\mathcal D^-\varphi_j+\mathcal S^-\psi_j)$ with $M(\varphi_j,\psi_j)=(\tilde g_{1,j},0)$. The densities are uniformly bounded in $L^p$ (Remark 4.4).
--   2. Localise with $\chi$ to a $C^{2,\alpha}$ domain $\Omega$; the far part is controlled by (2.8).
--   3. Replace $G^-$ by $\Phi_{k_-}$, using the regularity of $P^-$.
--   4. Show from the first row of $M\Phi_j=G_j$ that $\varphi_j-\frac{2(1-\mu)}{1+\mu}\Phi_{k_+}(\cdot,x_j)$ is bounded in $H^{1/2}$ near $x_0$.
--   5. Compare with the Laplace double layer of $\Phi_0(\cdot,x_j)$ by elliptic regularity, which gives $\|w_{2,j}+\frac{1-\mu}{\mu(1+\mu)}\Phi_0(\cdot,x_j)\|_{H^1(D_0)}\le C$.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, proof of Theorem 5.2, pp. 18-21 (construction of w_j via the integral equation M Phi_j = G_j, localisation with the cutoff chi and the auxiliary domain Omega, and the final estimate ||w_{2,j} + (1-mu)/(mu(1+mu)) Phi_0(., x_j)||_{H^1(D_0)} <= C).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Theorem 5.2 (proof, pp. 18–21): there are a cutoff `χ` and TSP solutions `w_j` with data
`((μ⁻¹ - 1)χΦ_{k₊}(·,x_j), 0)` such that `w_{2,j} - (μ-1)/(μ(μ+1)) Φ₀(·,x_j)` is bounded in
`H¹(D₀)` uniformly in `j` (the paper's estimate `‖w_{2,j} + (1-μ)/(μ(1+μ)) Φ₀(·,x_j)‖_{H¹(D₀)} ≤ C`). -/
theorem point_source_model_bound_phi0 (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hf2 : IsC2Lambda lam f)
    (kp km μ : ℝ) (hpar : ParamCond kp km μ) (s0 : ℝ) :
    ∃ δ0 > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < δ0 →
      ∀ D0 : Set R2, IsC2LambdaDomain lam D0 →
        Metric.ball (gpt f s0) (2 * δ) ∩ Dminus f ⊆ D0 → D0 ⊆ Dminus f →
        ∃ χ : R2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
          (∀ x ∈ Metric.ball (gpt f s0) 1, χ x = 1) ∧
        ∃ W : ℕ → (R2 → ℂ) × (R2 → ℂ),
          (∀ j : ℕ, 1 ≤ j → IsTSPSolution f kp km μ
            (fun s => ((μ⁻¹ - 1 : ℝ) : ℂ) * (χ (gpt f s) : ℂ) *
              Phi kp (gpt f s) (gpt f s0 - (δ / (j : ℝ)) • normal f s0))
            (fun _ => 0) (W j).1 (W j).2) ∧
          ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j →
            h1Norm D0 (fun x => (W j).2 x - (((μ - 1) / (μ * (μ + 1)) : ℝ) : ℂ) *
              Phi 0 x (gpt f s0 - (δ / (j : ℝ)) • normal f s0)) ≤ ENNReal.ofReal C := by sorry

end RoughSurfaceScattering
