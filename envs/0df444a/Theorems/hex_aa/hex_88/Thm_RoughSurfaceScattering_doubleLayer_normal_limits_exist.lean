-- Prove2me | Theorems.hex_aa.hex_88.Thm_RoughSurfaceScattering_doubleLayer_normal_limits_exist
-- name    : RoughSurfaceScattering.doubleLayer_normal_limits_exist
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T00:08:11.513256+00:00
-- url     : https://prove2.me/theorems/aa8808f9-c50c-5613-95fb-cbae7992dddc
-- title:
--   Continuity of the normal derivative of the impedance double layer across the interface
-- statement:
--   Let $f\in BC^{1,1}$, $k>0$, $0<\alpha<1$, $\sigma=\pm1$, and $\sigma(f(t)-a)>0$ for all $t$. Let $\varphi\in BC^{1,\alpha}(\Gamma)$ and $\mathcal D\varphi(x)=\int_\Gamma\partial_{n'(y)}G_k^{\sigma(I)}(x,y;a)\varphi(y)\,ds(y)$. Then at each $x^*=(s,f(s))$ the limits of $\partial_{\nu(s)}\mathcal D\varphi(x)$ as $x\to x^*$ within $D^+$ and within $D^-$ exist and coincide.
--   *Proof sketch.*
--   1. Split $G=\Phi_k+R$, where $R$ is smooth in a neighbourhood of $\Gamma$ because the image line $x_2=a$ is strictly on one side of $\Gamma$. The $R$-part and the far part of $\Gamma$ give a $C^1$ contribution near $x^*$.
--   2. For the $\Phi_k$-part, localised by a cutoff, the Lyapunov–Tauber theorem (Colton–Kress Thm 3.2) applies: for a $C^{1,\alpha}$ density on a $C^{1,\alpha}$ (here $C^{1,1}$) curve, the normal derivative of the double layer has equal one-sided limits.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 (jump relations (4.19)-(4.20), citing [42, Lemma 4.1]); Lyapunov-Tauber theorem: D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thm. 3.2 (continuity of the normal derivative of the double-layer potential with C^{1,alpha} density).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem doubleLayer_normal_limits_exist (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (haf : ∀ t, 0 < σ * (f t - a)) (φ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (s : ℝ) :
    ∃ c : ℂ,
      Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f k a σ φ y) x (normal f s))
        (𝓝[Dplus f] (gpt f s)) (𝓝 c) ∧
      Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f k a σ φ y) x (normal f s))
        (𝓝[Dminus f] (gpt f s)) (𝓝 c) := by
  sorry

end RoughSurfaceScattering
