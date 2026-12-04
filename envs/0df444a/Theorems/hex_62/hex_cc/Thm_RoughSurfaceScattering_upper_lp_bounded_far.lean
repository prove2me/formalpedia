-- Prove2me | Theorems.hex_62.hex_cc.Thm_RoughSurfaceScattering_upper_lp_bounded_far
-- name    : RoughSurfaceScattering.upper_lp_bounded_far
-- status  : Open
-- author  : @もち
-- created : 2026-12-04T00:34:57.186796+00:00
-- url     : https://prove2.me/theorems/62cce88a-f016-54c5-add9-9d679ae551ce
-- title:
--   Boundedness of the upper layer potential away from the interface
-- statement:
--   Let $f\in BC^{1,1}$, $k_+>0$, $h_-<\inf f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$, and $h>\sup f$. Then $\mathcal D^+\varphi+\mathcal S^+\psi$, built with $G_{k_+}^{+(I)}(\cdot,\cdot;h_-)$, is bounded on $\{x_2\ge h\}$.
--   *Proof sketch.*
--   1. For $x_2\ge h$ and $y\in\Gamma$, $|x-y|\ge h-\sup f>0$ and $x$ stays away from the image line.
--   2. The impedance Green's function satisfies the uniform bound $|G(x,y)|+|\nabla_yG(x,y)|\le C(1+|x_1-y_1|)^{-3/2}$ there; for large $x_2$ use the decay in $|x-y'|$.
--   3. Since $\varphi,\psi$ and the arc density are bounded, the integrals are bounded by $C\int(1+|x_1-t|)^{-3/2}\,dt<\infty$, uniformly in $x$.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 (boundedness of the layer potentials, using the decay of the impedance Green's function, Section 2, p. 7, and [DTS03] / Chandler-Wilde & Zhang, impedance half-plane Green's function bounds |G|,|grad G| <= C (1+|x_1-y_1|)^{-3/2}).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem upper_lp_bounded_far (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp : ℝ) (hkp : 0 < kp)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm : ℝ) (hhm : hm < finf f) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (h : ℝ) (hh : fsup f < h) :
    ∃ C : ℝ, ∀ x : R2, h ≤ x 1 →
      ‖doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x‖ ≤ C := by
  sorry

end RoughSurfaceScattering
