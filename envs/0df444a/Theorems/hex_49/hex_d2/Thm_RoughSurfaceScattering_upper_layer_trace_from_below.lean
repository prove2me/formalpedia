-- Prove2me | Theorems.hex_49.hex_d2.Thm_RoughSurfaceScattering_upper_layer_trace_from_below
-- name    : RoughSurfaceScattering.upper_layer_trace_from_below
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T02:09:43.878552+00:00
-- url     : https://prove2.me/theorems/49d2ea9a-2535-521f-9b9e-cec63c15d401
-- title:
--   Jump relation from below for the layer potentials with the upper half-plane impedance kernel
-- statement:
--   Let $f\in BC^{1,1}$, $k>0$, $a<\inf f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$. Use the layer potentials with kernel $G^{+(I)}_k(\cdot,\cdot;a)$ (smooth off the diagonal for $x_2,y_2>a$) and normal $n'$ pointing into $D^+$. Then for every $s$:
--   $(\mathcal D\varphi+\mathcal S\psi)(x)\to(\mathcal D\varphi+\mathcal S\psi)(s,f(s))-\varphi(s)/2$ as $x\to(s,f(s))$ with $x\in D^-$.
--   *Proof sketch.*
--   1. Near $(s,f(s))$ all points satisfy $x_2>a$, so the kernel is $\Phi_k$ plus a part smooth near $\Gamma$.
--   2. The smooth part and the far part of the integral are continuous by dominated convergence, with kernel decay $(1+|x_1-t|)^{-3/2}$.
--   3. The local $\Phi_k$ part obeys the classical jump relations on a $C^{1,1}$ arc with Hölder densities (Colton–Kress Thm 3.1). The single layer is continuous. The double layer tends to $K\varphi-\varphi/2$ from the side opposite to the normal, i.e. from $D^-$.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 (jump relations); D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thm. 3.1 (single layer continuous; double layer limit K phi - phi/2 from the side opposite to the normal); B. Zhang and S. N. Chandler-Wilde, Integral equation methods for scattering by infinite rough surfaces, Math. Methods Appl. Sci. 26 (2003), Sect. 3.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem upper_layer_trace_from_below (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : a < finf f) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (s : ℝ) :
    Tendsto (fun x => doubleLayer f k a 1 φ x + singleLayer f k a 1 ψ x)
      (𝓝[Dminus f] (gpt f s))
      (𝓝 (doubleLayer f k a 1 φ (gpt f s) + singleLayer f k a 1 ψ (gpt f s) - φ s / 2)) := by
  sorry

end RoughSurfaceScattering
