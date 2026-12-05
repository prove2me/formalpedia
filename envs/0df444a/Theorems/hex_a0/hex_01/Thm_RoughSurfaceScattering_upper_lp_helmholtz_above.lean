-- Prove2me | Theorems.hex_a0.hex_01.Thm_RoughSurfaceScattering_upper_lp_helmholtz_above
-- name    : RoughSurfaceScattering.upper_lp_helmholtz_above
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T16:35:15.288522+00:00
-- url     : https://prove2.me/theorems/a0013339-1793-5e68-803f-4561db60bfd5
-- title:
--   The upper layer potential solves the Helmholtz equation above the interface
-- statement:
--   Let $f\in BC^{1,1}$, $k_+>0$, $0<\alpha<1$, $h_-<\inf f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$, and let $u=\mathcal D^+\varphi+\mathcal S^+\psi$ be built on $G_{k_+}^{+(I)}(\cdot,\cdot;h_-)$. Then $u\in C^2(D^+)$ and $\Delta u+k_+^2u=0$ in $D^+$.
--   *Proof ([42, Lemma 4.1]).* The kernels are smooth Helmholtz solutions in $x$ away from $\Gamma$. By (2.6), their $x$-derivatives up to order two are dominated, locally uniformly in $x\in D^+$, by an integrable function of $y$, so one may differentiate under the integral sign.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 (layer potentials (4.1) with kernel G^{+(I)}_{k_+}(., .; h_-), the ansatz (4.2) and the properties used in the proof of Theorem 4.2), citing [42] (Zhang & Chandler-Wilde, Lemmas 4.1-4.4).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Section 4 ([42, Lemma 4.1]): the upper layer potential is `C²` and solves the Helmholtz equation in `D^+`. -/
theorem upper_lp_helmholtz_above (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp : ℝ) (hkp : 0 < kp)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm : ℝ) (hhm : hm < finf f) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) :
    ContDiffOn ℝ 2 (fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x) (Dplus f) ∧ IsHelmholtzOn (Dplus f) kp (fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x) := by
  sorry

end RoughSurfaceScattering
