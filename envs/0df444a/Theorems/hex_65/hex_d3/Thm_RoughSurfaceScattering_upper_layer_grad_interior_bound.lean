-- Prove2me | Theorems.hex_65.hex_d3.Thm_RoughSurfaceScattering_upper_layer_grad_interior_bound
-- name    : RoughSurfaceScattering.upper_layer_grad_interior_bound
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T02:03:07.769615+00:00
-- url     : https://prove2.me/theorems/65d3c75d-34e0-57c7-b30f-0d126e1075d5
-- title:
--   Boundedness of the gradient of the upper layer potentials in the strip above Gamma
-- statement:
--   Under the hypotheses above, let $h>\sup f$. Then $\nabla(\mathcal D\varphi+\mathcal S\psi)$ is bounded on $\{x\in D^+: x_2\le h\}$.
--   *Proof sketch.* The far part of the integrals is bounded by kernel-derivative decay $(1+|x_1-t|)^{-3/2}$. The near part is bounded by the uniform $C^{1,\alpha}$ estimates for layer potentials on $C^{1,1}$ arcs (Colton–Kress Thms 3.2–3.3), which depend only on $\|f\|_{BC^{1,1}}$ and the density norms.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 ([42, Lemma 4.1]: layer potentials with densities in BC^{1,alpha} x BC^{0,alpha} are BC^1 up to Gamma); D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thms. 3.2-3.3 (gradients of layer potentials extend continuously to the boundary); B. Zhang and S. N. Chandler-Wilde, Integral equation methods for scattering by infinite rough surfaces, Math. Methods Appl. Sci. 26 (2003), Sect. 3.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem upper_layer_grad_interior_bound (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp : ℝ) (hkp : 0 < kp)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm : ℝ) (hhm : hm < finf f) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (h : ℝ) (hh : fsup f < h) :
    ∃ C : ℝ, ∀ x ∈ Dplus f, x 1 ≤ h →
      ‖fderiv ℝ (fun y => doubleLayer f kp hm 1 φ y + singleLayer f kp hm 1 ψ y) x‖ ≤ C := by
  sorry

end RoughSurfaceScattering
