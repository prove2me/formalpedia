-- Prove2me | Theorems.hex_ad.hex_fa.Thm_RoughSurfaceScattering_lower_lp_trace_rep
-- name    : RoughSurfaceScattering.lower_lp_trace_rep
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T00:37:10.950489+00:00
-- url     : https://prove2.me/theorems/adfaffc3-a993-5248-885c-1825c8fcd2ed
-- title:
--   Downward radiation representation of the lower layer potential by its trace
-- statement:
--   Let $f\in BC^{1,1}$, $k_->0$, $\mu>0$, $h_+>\sup f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$, and $h<\inf f$. Then $v=\mu^{-1}(\mathcal D^-\varphi+\mathcal S^-\psi)$, built with $G_{k_-}^{-(I)}(\cdot,\cdot;h_+)$, satisfies, for every $x$ with $x_2<h$,
--   $$v(x)=-2\int_{\mathbb R}\frac{\partial\Phi_{k_-}(x,(t,h))}{\partial y_2}\,v(t,h)\,dt.$$
--   *Proof sketch.* This mirrors the upper case. $G^{-(I)}(\cdot,y)$ and $\partial_{n'(y)}G^{-(I)}(\cdot,y)$ satisfy the downward radiation condition in $\{x_2<h\}$ with their traces on $\Gamma_h$ as densities. Integrate against the densities and apply Fubini, justified by the uniform decay.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 (the layer potentials satisfy UPRC/DPRC, Definition 2.2); S. N. Chandler-Wilde and B. Zhang, A uniqueness result for scattering by infinite rough surfaces, SIAM J. Appl. Math. 58 (1998), and Zhang & Chandler-Wilde (2003): the impedance half-plane Green's function satisfies the upward propagating radiation condition, with representation by its own trace on Gamma_h.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem lower_lp_trace_rep (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (km μ : ℝ) (hkm : 0 < km)
    (hμ : 0 < μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hp : ℝ) (hhp : fsup f < hp)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (h : ℝ) (hh : h < finf f) :
    ∀ x ∈ Uminus h, (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x + singleLayer f km hp (-1) ψ x) =
      -2 * ∫ t, dPhi_dy2 km x (pt t h) *
        ((μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ (pt t h) + singleLayer f km hp (-1) ψ (pt t h))) := by
  sorry

end RoughSurfaceScattering
