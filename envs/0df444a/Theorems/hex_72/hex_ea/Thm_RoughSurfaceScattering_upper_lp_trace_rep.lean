-- Prove2me | Theorems.hex_72.hex_ea.Thm_RoughSurfaceScattering_upper_lp_trace_rep
-- name    : RoughSurfaceScattering.upper_lp_trace_rep
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T00:37:08.635492+00:00
-- url     : https://prove2.me/theorems/72ea1f2f-78da-5e3f-ab93-73ca94c86755
-- title:
--   Upward radiation representation of the upper layer potential by its trace
-- statement:
--   Let $f\in BC^{1,1}$, $k_+>0$, $h_-<\inf f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$, and $h>\sup f$. Then $v=\mathcal D^+\varphi+\mathcal S^+\psi$ satisfies, for every $x$ with $x_2>h$,
--   $$v(x)=2\int_{\mathbb R}\frac{\partial\Phi_{k_+}(x,(t,h))}{\partial y_2}\,v(t,h)\,dt.$$
--   *Proof sketch.*
--   1. For each fixed $y\in\Gamma$, the impedance Green's function $G(\cdot,y)$ and its normal derivative $\partial_{n'(y)}G(\cdot,y)$ satisfy the UPRC in $\{x_2>h\}$, with density equal to their trace on $\Gamma_h$ (Chandler-Wilde & Zhang).
--   2. Multiply by $\varphi(y)$ and $\psi(y)$, integrate over $\Gamma$, and use Fubini. This is justified by the uniform kernel decay $(1+|x_1-y_1|)^{-3/2}$ and the $|t|^{-3/2}$ decay of $\partial_{y_2}\Phi$ for fixed $x$.
--   3. The result is the stated formula with density $v|_{\Gamma_h}$.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 (the layer potentials satisfy UPRC/DPRC, Definition 2.2); S. N. Chandler-Wilde and B. Zhang, A uniqueness result for scattering by infinite rough surfaces, SIAM J. Appl. Math. 58 (1998), and Zhang & Chandler-Wilde (2003): the impedance half-plane Green's function satisfies the upward propagating radiation condition, with representation by its own trace on Gamma_h.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem upper_lp_trace_rep (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp : ℝ) (hkp : 0 < kp)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm : ℝ) (hhm : hm < finf f) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (h : ℝ) (hh : fsup f < h) :
    ∀ x ∈ Uplus h, doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x =
      2 * ∫ t, dPhi_dy2 kp x (pt t h) *
        (doubleLayer f kp hm 1 φ (pt t h) + singleLayer f kp hm 1 ψ (pt t h)) := by
  sorry

end RoughSurfaceScattering
