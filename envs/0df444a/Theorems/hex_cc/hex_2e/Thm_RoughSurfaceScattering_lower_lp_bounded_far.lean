-- Prove2me | Theorems.hex_cc.hex_2e.Thm_RoughSurfaceScattering_lower_lp_bounded_far
-- name    : RoughSurfaceScattering.lower_lp_bounded_far
-- status  : Open
-- author  : @もち
-- created : 2026-12-04T00:34:57.531682+00:00
-- url     : https://prove2.me/theorems/cc2ef2ec-d11e-5c42-a1b3-7801f687da5b
-- title:
--   Boundedness of the lower layer potential away from the interface
-- statement:
--   Let $f\in BC^{1,1}$, $k_->0$, $\mu>0$, $h_+>\sup f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$, and $h<\inf f$. Then $\mu^{-1}(\mathcal D^-\varphi+\mathcal S^-\psi)$, built with $G_{k_-}^{-(I)}(\cdot,\cdot;h_+)$, is bounded on $\{x_2\le h\}$.
--   *Proof sketch.* This mirrors the upper case. For $x_2\le h$, $\operatorname{dist}(x,\Gamma)\ge\inf f-h>0$, and the impedance Green's function decays like $(1+|x_1-y_1|)^{-3/2}$ uniformly. With bounded densities, the integrals are uniformly bounded.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 (boundedness of the layer potentials, using the decay of the impedance Green's function, Section 2, p. 7, and [DTS03] / Chandler-Wilde & Zhang, impedance half-plane Green's function bounds |G|,|grad G| <= C (1+|x_1-y_1|)^{-3/2}).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem lower_lp_bounded_far (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (km μ : ℝ) (hkm : 0 < km)
    (hμ : 0 < μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hp : ℝ) (hhp : fsup f < hp)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (h : ℝ) (hh : h < finf f) :
    ∃ C : ℝ, ∀ x : R2, x 1 ≤ h →
      ‖(μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x + singleLayer f km hp (-1) ψ x)‖ ≤ C := by
  sorry

end RoughSurfaceScattering
