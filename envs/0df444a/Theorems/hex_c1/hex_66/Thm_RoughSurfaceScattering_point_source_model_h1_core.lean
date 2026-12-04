-- Prove2me | Theorems.hex_c1.hex_66.Thm_RoughSurfaceScattering_point_source_model_h1_core
-- name    : RoughSurfaceScattering.point_source_model_h1_core
-- status  : Open
-- author  : @もち
-- created : 2026-12-04T02:33:51.92287+00:00
-- url     : https://prove2.me/theorems/c166f89b-b661-5517-b0ae-cb091c44f05d
-- title:
--   Uniform H1 bound for the cut-off point-source transmission solutions minus the Laplace model singularity
-- statement:
--   Let $f$, $\lambda$, $k_\pm$, $\mu$ and $s_0$ be as in Theorem 5.3. There is $\delta_0>0$ such that the following holds for $0<\delta<\delta_0$, every $C^{2,\lambda}$ domain $D_0$ with $B((s_0,f(s_0)),2\delta)\cap D^-\subseteq D_0\subseteq D^-$, every smooth compactly supported $\chi$ equal to $1$ on $B((s_0,f(s_0)),1)$, and every family $W_j$ ($j\ge1$) of transmission solutions with data $((\mu^{-1}-1)\chi\Phi_{k_+}(\cdot,z_j),0)$. Namely, $\|W_j^- -\tfrac{\mu-1}{\mu(\mu+1)}\Phi_0(\cdot,z_j)\|_{H^1(D_0)}$ is bounded uniformly in $j$.
--   *Proof sketch* (Wu–Yang, proof of Thm 5.3).
--   1. Near $(s_0,f(s_0))$, compare $W_j$ with the explicit two-medium Laplace solution for a flat interface (reflection and transmission coefficients for $\mu$). This produces the model term $\tfrac{\mu-1}{\mu(\mu+1)}\Phi_0(\cdot,z_j)$.
--   2. The difference solves a transmission problem with data bounded in $H^{1/2}\times H^{-1/2}$ uniformly in $j$, thanks to the cancellation of the leading singularity and the $C^{2,\lambda}$ flattening.
--   3. The local well-posedness estimate (itp_local_estimate) then gives the uniform $H^1(D_0)$ bound.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 5, proof of Theorem 5.3 (point source with cut-off, model singular part (mu-1)/(mu(mu+1)) Phi_0).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem point_source_model_h1_core (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hf2 : IsC2Lambda lam f)
    (kp km μ : ℝ) (hpar : ParamCond kp km μ) (s0 : ℝ) :
    ∃ δ0 > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < δ0 →
      ∀ D0 : Set R2, IsC2LambdaDomain lam D0 →
        Metric.ball (gpt f s0) (2 * δ) ∩ Dminus f ⊆ D0 → D0 ⊆ Dminus f →
        ∀ χ : R2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
          (∀ x ∈ Metric.ball (gpt f s0) 1, χ x = 1) →
        ∀ W : ℕ → (R2 → ℂ) × (R2 → ℂ),
          (∀ j : ℕ, 1 ≤ j → IsTSPSolution f kp km μ
            (fun s => ((μ⁻¹ - 1 : ℝ) : ℂ) * (χ (gpt f s) : ℂ) *
              Phi kp (gpt f s) (gpt f s0 - (δ / (j : ℝ)) • normal f s0))
            (fun _ => 0) (W j).1 (W j).2) →
          ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j →
            h1Norm D0 (fun x => (W j).2 x - (((μ - 1) / (μ * (μ + 1)) : ℝ) : ℂ) *
              Phi 0 x (gpt f s0 - (δ / (j : ℝ)) • normal f s0)) ≤ ENNReal.ofReal C := by
  sorry

end RoughSurfaceScattering
