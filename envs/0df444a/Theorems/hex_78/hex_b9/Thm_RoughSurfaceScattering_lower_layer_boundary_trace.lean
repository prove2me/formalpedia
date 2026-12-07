-- Prove2me | Theorems.hex_78.hex_b9.Thm_RoughSurfaceScattering_lower_layer_boundary_trace
-- name    : RoughSurfaceScattering.lower_layer_boundary_trace
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T01:55:47.761685+00:00
-- url     : https://prove2.me/theorems/78b909b5-ab45-4da6-bef6-ed4b1bc77ae2
-- title:
--   Jump relation from below for the lower layer potentials and continuity of their direct value on Gamma
-- statement:
--   Let $f\in BC^{1,1}$, $k_->0$, $h_+>\sup f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$. Use the layer potentials with kernel $G^{-(I)}_{k_-}(\cdot,\cdot;h_+)$ and normal $n'$ pointing into $D^+$ (i.e. out of $D^-$). Then for every $s$:
--   $(\mathcal D\varphi+\mathcal S\psi)(x)\to(\mathcal D\varphi+\mathcal S\psi)(s,f(s))-\varphi(s)/2$ as $x\to(s,f(s))$ with $x\in D^-$.
--   Also, $t\mapsto(\mathcal D\varphi+\mathcal S\psi)(t,f(t))$ is continuous.
--   *Proof sketch.* Same as the upper case. The double layer limit from the side opposite to the normal is $K\varphi-\varphi/2$ (Colton–Kress Thm 3.1), and the single layer is continuous.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 (jump relations of the layer potentials, used for the ansatz (4.5)); D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thm. 3.1 (jump relations: single layer continuous, double layer jumps by +-phi/2, direct values continuous on Gamma); B. Zhang and S. N. Chandler-Wilde, Integral equation methods for scattering by infinite rough surfaces, Math. Methods Appl. Sci. 26 (2003), Sect. 3 (layer potentials with impedance half-plane Green's function on rough surfaces).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem lower_layer_boundary_trace (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (km : ℝ) (hkm : 0 < km)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hp : ℝ) (hhp : fsup f < hp) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) :
    (∀ s : ℝ, Tendsto (fun x => doubleLayer f km hp (-1) φ x + singleLayer f km hp (-1) ψ x)
        (𝓝[Dminus f] (gpt f s))
        (𝓝 (doubleLayer f km hp (-1) φ (gpt f s) + singleLayer f km hp (-1) ψ (gpt f s) +
          -(φ s / 2)))) ∧
      Continuous (fun t => doubleLayer f km hp (-1) φ (gpt f t) +
        singleLayer f km hp (-1) ψ (gpt f t)) := by
  sorry

end RoughSurfaceScattering
