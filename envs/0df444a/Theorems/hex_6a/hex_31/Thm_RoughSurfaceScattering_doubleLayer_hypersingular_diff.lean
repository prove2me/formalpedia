-- Prove2me | Theorems.hex_6a.hex_31.Thm_RoughSurfaceScattering_doubleLayer_hypersingular_diff
-- name    : RoughSurfaceScattering.doubleLayer_hypersingular_diff
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T23:55:29.789746+00:00
-- url     : https://prove2.me/theorems/6a31c617-2575-5401-87c2-3db508ff8e6a
-- title:
--   Difference of hypersingular normal-derivative limits of the two impedance double layers
-- statement:
--   Let $(k_+,k_-,\mu)$ satisfy the parameter condition, $h_-<\inf f$, $\sup f<h_+$, and $\varphi\in BC^{1,\alpha}(\Gamma)$. Let $\mathcal D^+\varphi$ be the double layer with $G^+=G_{k_+}^{+(I)}(\cdot,\cdot;h_-)$ and $\mathcal D^-\varphi$ the one with $G^-=G_{k_-}^{-(I)}(\cdot,\cdot;h_+)$. If $a_1$ is the limit of $\partial_n\mathcal D^+\varphi$ from $D^+$ and $b_1$ is the limit of $\partial_n\mathcal D^-\varphi$ from $D^-$ at $x^*=(s,f(s))$, with $n=\nu(s)$, then
--   $$a_1-b_1=\int_\Gamma\frac{\partial^2(G^--G^+)(x^*,y)}{\partial n'(x^*)\partial n'(y)}\varphi(y)\,ds(y).$$
--   *Proof sketch.*
--   1. By the Lyapunov–Tauber theorem (Colton–Kress Thm 3.2), $\partial_{n'}\mathcal D\varphi$ is continuous across $\Gamma$ for $\varphi\in C^{1,\alpha}$. Its boundary value is the hypersingular operator $T\varphi$, defined as a finite part.
--   2. The difference $G^--G^+=(\Phi_{k_-}-\Phi_{k_+})+(\text{smooth})$. Since $\Phi_{k_-}-\Phi_{k_+}=O(r^2\log r)$, the mixed second normal derivative has only a logarithmic singularity and is integrable. Hence $T^-\varphi-T^+\varphi$ is the ordinary integral with kernel $\partial^2(G^--G^+)/\partial n'(x)\partial n'(y)$.
--   3. The sign: $a_1=-T^+\varphi(s)$ and $b_1=-T^-\varphi(s)$, because $n=-n'$.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4, jump relations (4.19)-(4.20) and the operator M (eq. (4.14)); classical single-layer normal-derivative jump: D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thm. 3.1; hypersingular difference T_{k1}-T_{k2} with weakly singular kernel: Colton-Kress Thm. 3.2 and Sec. 3.1, and [DTS03] (Zhang, Chandler-Wilde) Section 4.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem doubleLayer_hypersingular_diff (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ)
    (hhm : hm < finf f) (hhp : fsup f < hp) (φ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (s : ℝ) (a1 b1 : ℂ)
    (ha : Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f kp hm 1 φ y) x (normal f s))
        (𝓝[Dplus f] (gpt f s)) (𝓝 a1))
    (hb : Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f km hp (-1) φ y) x (normal f s))
        (𝓝[Dminus f] (gpt f s)) (𝓝 b1)) :
    a1 - b1 = bdryInt f (dnxdnyGam f (fun x y => Gimp km hp (-1) x y - Gimp kp hm 1 x y)) φ s := by
  sorry

end RoughSurfaceScattering
