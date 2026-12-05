-- Prove2me | Theorems.hex_b2.hex_fe.Thm_RoughSurfaceScattering_upper_potential_helmholtz_below
-- name    : RoughSurfaceScattering.upper_potential_helmholtz_below
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T15:00:09.148971+00:00
-- url     : https://prove2.me/theorems/b2fe49fb-2bb6-58ba-9eeb-bd1a2567acb6
-- title:
--   The upper layer potential solves the Helmholtz equation below the interface
-- statement:
--   Let $f\in BC^{1,1}$, $k_+>0$, $0<\alpha<1$, $h_-<\inf f$, $\varphi\in BC^{1,\alpha}(\Gamma)$ and $\psi\in BC^{0,\alpha}(\Gamma)$. The upper layer potential $u_+=\mathcal D^+\varphi+\mathcal S^+\psi$ (kernel $G_{k_+}^{+(I)}(\cdot,\cdot;h_-)$) is $C^2$ in $D^-\cap U_{h_-}^+=\{x:\ h_-<x_2<f(x_1)\}$ and satisfies $\Delta u_++k_+^2u_+=0$ there.
--   *Proof.* For fixed $y\in\Gamma$, $G_{k_+}^{+(I)}(\cdot,y;h_-)$ is smooth and solves the Helmholtz equation in $U_{h_-}^+\setminus\{y\}$. For $x$ at positive distance from $\Gamma$, the kernels and their $x$-derivatives up to order two are dominated by an integrable function of $y$ by (2.6). So one may differentiate under the integral sign ([42, Lemma 4.1-4.4]).
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 (layer potentials (4.1) with the impedance Green's function G^{+(I)}(., .; h_-) of the half plane U_{h_-}^+), properties from [42, Lemma 4.1-4.4] (Zhang & Chandler-Wilde).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Section 4 ([42, Lemma 4.1–4.4]): the upper layer potential `𝒟⁺φ + 𝒮⁺ψ`, built on the impedance
Green's function `G_{k₊}^{+(I)}(·,·;h₋)` of the half plane `U_{h₋}^+`, is `C²` and solves the
Helmholtz equation with wavenumber `k₊` also below `Γ`, in `D^- ∩ U_{h₋}^+`. -/
theorem upper_potential_helmholtz_below (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp : ℝ) (hkp : 0 < kp)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm : ℝ) (hhm : hm < finf f)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) :
    ContDiffOn ℝ 2 (fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x)
        (Dminus f ∩ {x | hm < x 1}) ∧
      IsHelmholtzOn (Dminus f ∩ {x | hm < x 1}) kp
        (fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x) := by
  sorry

end RoughSurfaceScattering
