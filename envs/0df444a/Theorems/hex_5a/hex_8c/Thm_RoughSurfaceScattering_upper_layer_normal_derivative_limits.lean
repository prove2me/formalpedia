-- Prove2me | Theorems.hex_5a.hex_8c.Thm_RoughSurfaceScattering_upper_layer_normal_derivative_limits
-- name    : RoughSurfaceScattering.upper_layer_normal_derivative_limits
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T03:49:54.609809+00:00
-- url     : https://prove2.me/theorems/5a8cf313-8afd-503e-bf2f-e23680f50695
-- title:
--   Normal-derivative jump relations for the upper impedance layer potentials on a rough boundary
-- statement:
--   Let $f\in BC^{1,1}$, $k>0$, $0<\alpha<1$, $a<f(t)$ for all $t$, and use the kernel $G=G^{+(I)}_k(\cdot,\cdot;a)$. Let $\nu$ be the normal $n$ (pointing into $D^-$), and $n'=-\nu$.
--   (a) **Lyapunov–Tauber.** For $\varphi\in BC^{1,\alpha}(\Gamma)$ and every $s$, the normal derivatives $\partial_\nu\mathcal D\varphi(x)$ have one common limit as $x\to(s,f(s))$ from $D^+$ and from $D^-$.
--   (b) **Single layer.** For $\psi\in BC^{0,\alpha}(\Gamma)$, $\partial_\nu\mathcal S\psi(x)\to-\int_\Gamma\partial_{n'(x)}G(x,y)\psi(y)\,ds(y)\pm\psi(s)/2$ from $D^\pm$.
--   *Proof sketch.*
--   1. Write $G=\Phi_k+R$ with $R$ smooth near $\Gamma$, so its contribution to the normal derivatives is continuous across $\Gamma$.
--   2. For the $\Phi_k$ part on a $C^{1,1}$ arc, apply the classical jump relations (Colton–Kress Thm 3.1):
--      - $\partial_{n'}\mathcal S\psi\to K'\psi\mp\psi/2$ from the side $n'$ points into / away from. Since $\nu=-n'$, this gives the stated signs.
--      - For $\varphi\in C^{1,\alpha}$, the normal derivative of the double layer is continuous across $\Gamma$ (Lyapunov–Tauber; Colton–Kress Thm 3.2 / Maue).
--   3. The tails are controlled by the decay $(1+|x_1-y_1|)^{-3/2}$ of $G$ and its derivatives.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 (jump relations (4.19)-(4.20) for normal derivatives; [42, Lemma 4.1]); D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thm. 3.1 (normal derivative of the single layer jumps by -+psi/2 around K' psi; Lyapunov-Tauber: normal derivative of the double layer is continuous across Gamma) and Thm. 3.2.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem upper_layer_normal_derivative_limits (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : ∀ t, a < f t) :
    (∀ φ : ℝ → ℂ, IsBC1AlphaGam f α φ → ∀ s : ℝ, ∃ c : ℂ,
      Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x (normal f s))
        (𝓝[Dplus f] (gpt f s)) (𝓝 c) ∧
      Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x (normal f s))
        (𝓝[Dminus f] (gpt f s)) (𝓝 c)) ∧
    (∀ ψ : ℝ → ℂ, IsBC0AlphaGam f α ψ → ∀ s : ℝ,
      Tendsto (fun x => fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x (normal f s))
        (𝓝[Dplus f] (gpt f s))
        (𝓝 (-bdryInt f (dnxGam f (Gimp k a 1)) ψ s + ψ s / 2)) ∧
      Tendsto (fun x => fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x (normal f s))
        (𝓝[Dminus f] (gpt f s))
        (𝓝 (-bdryInt f (dnxGam f (Gimp k a 1)) ψ s - ψ s / 2))) := by
  sorry

end RoughSurfaceScattering
