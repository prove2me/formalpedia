-- Prove2me | Theorems.hex_85.hex_1e.Thm_RoughSurfaceScattering_lower_ansatz_grad_boundary_limit
-- name    : RoughSurfaceScattering.lower_ansatz_grad_boundary_limit
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T01:33:36.440238+00:00
-- url     : https://prove2.me/theorems/851e51d1-0da5-538c-9b56-e7d04d2c9b10
-- title:
--   Boundary limit and boundedness of the gradient of the lower layer potential on the strip
-- statement:
--   Let $f\in BC^{1,1}$, $k_->0$, $\mu>0$, $h_+>\sup f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$, and $h<\inf f$. There is $g:\mathbb R\to L(\mathbb R^2,\mathbb C)$ with the following properties. Let $Du(x)=\nabla(\mu^{-1}(\mathcal D\varphi+\mathcal S\psi))(x)$ for $x\in D^-$ and $Du(x)=g(x_1)$ for $x\in\Gamma$, with $G_{k_-}^{-(I)}(\cdot,\cdot;h_+)$. Then $Du(x)\to g(s)$ as $x\to(s,f(s))$ within $\overline{D^-}\setminus U_h^-$, and $Du$ is bounded there.
--   *Proof sketch.* As in the upper case: the gradients of both layers extend continuously from $D^-$ to $\Gamma$ (Colton–Kress Thms 3.2–3.3), uniformly along $\Gamma$, and are bounded by uniform local estimates and kernel decay.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 ([42, Lemma 4.1]: the layer potentials with densities in BC^{1,alpha} x BC^{0,alpha} are BC^1 up to Gamma); D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thms. 3.2-3.3 (gradient of layer potentials extends continuously to the boundary).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem lower_ansatz_grad_boundary_limit (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (km μ : ℝ) (hkm : 0 < km)
    (hμ : 0 < μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hp : ℝ) (hhp : fsup f < hp)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (h : ℝ) (hh : h < finf f) :
    ∃ g : ℝ → (R2 →L[ℝ] ℂ),
      (∀ s : ℝ, Tendsto (fun x => if x 1 < f (x 0) then
          fderiv ℝ (fun y => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ y +
            singleLayer f km hp (-1) ψ y)) x else g (x 0))
        (𝓝[stripMinus f h] (gpt f s)) (𝓝 (g s))) ∧
      ∃ C : ℝ, ∀ x ∈ stripMinus f h, ‖(if x 1 < f (x 0) then
          fderiv ℝ (fun y => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ y +
            singleLayer f km hp (-1) ψ y)) x else g (x 0))‖ ≤ C := by
  sorry

end RoughSurfaceScattering
