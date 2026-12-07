-- Prove2me | Theorems.hex_4b.hex_8f.Thm_RoughSurfaceScattering_upper_double_layer_near_gamma_estimate
-- name    : RoughSurfaceScattering.upper_double_layer_near_gamma_estimate
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T11:48:35.342702+00:00
-- url     : https://prove2.me/theorems/4b8f7ca8-9846-52a0-b6b4-7a099261c0f6
-- title:
--   Hölder bound for the upper double-layer potential near the interface
-- statement:
--   Let $\Gamma=\{(s,f(s))\}$ with $f\in BC^{1,1}$, $k>0$, $0<\alpha<1$, $a<\inf f$, and let $\mathcal D$ be the double-layer potential with kernel $\partial_{\nu(y)}G^{+(I)}_k(\cdot,y;a)$. Let $D_0\subseteq D^+$ be open and bounded. Then there are $\eta>0$ and $C$ such that for all $\varphi\in BC^{1,\alpha}(\Gamma)$ and all $x\in D_0$ with $\operatorname{dist}(x,\Gamma)<\eta$:
--   $$|\mathcal D\varphi(x)|,\ |\nabla\mathcal D\varphi(x)|\le C\|\varphi\|_{1,\alpha,\Gamma}.$$
--
--   This is the near-boundary half of `upper_double_layer_interior_estimate`. The other half, points at distance $\ge\eta$ from $\Gamma$, is proved in the parent's assembly from the kernel decay `Gimp_offdiag_decay` (the $\partial_v$ bounds) by dominated differentiation.
--
--   *Proof sketch.*
--   1. Fix a cutoff $\chi$ equal to $1$ on the $2\eta$-neighbourhood of the projection of $\overline{D_0}$. Split $\varphi=\chi\varphi+(1-\chi)\varphi$.
--   2. The far part $(1-\chi)\varphi$ is controlled by $\|\varphi\|_\infty$ through the kernel decay.
--   3. For $\chi\varphi$, write $G=\Phi_k+R$, where $R$ is smooth near the compact piece of $\Gamma$.
--   4. For the $\Phi_k$ part, use Maue's identity: $\nabla\mathcal D_0\varphi$ is expressed through single-layer potentials of $\varphi\nu$ and of the surface gradient $\operatorname{Grad}\varphi\in C^{0,\alpha}$.
--   5. Then apply Colton–Kress Thms 2.12 and 2.17 for single layers (or Thms 2.15 and 2.23 directly). These give boundedness into $C^{1,\alpha}(\overline{D^+})$ on compact $C^2$ boundary pieces.
-- source:
--   D. Colton and R. Kress, Integral Equation Methods in Scattering Theory (Wiley 1983), Thms 2.15 and 2.23 (Hölder boundedness of the double-layer potential and its gradient up to the boundary for C^{1,α} densities); S. N. Chandler-Wilde, C. R. Ross and B. Zhang, Proc. R. Soc. Lond. A 455 (1999), Sec. 3; C. Wu and J. Yang, arXiv:2406.06129v2, Sec. 4.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Near-`Γ` part of `upper_double_layer_interior_estimate`: the Hölder bound for the upper
double-layer potential and its gradient at points of a bounded `D₀ ⊆ D⁺` lying within a small
distance `η` of `Γ`. -/
theorem upper_double_layer_near_gamma_estimate (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ)
    (hk : 0 < k) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : ∀ t, a < f t) :
    a < finf f →
    ∀ D0 : Set R2, IsOpen D0 → Bornology.IsBounded D0 → D0 ⊆ Dplus f →
      ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ φ : ℝ → ℂ, IsBC1AlphaGam f α φ → ∀ x ∈ D0,
        (∃ t, ‖x - gpt f t‖ < η) →
        ‖doubleLayer f k a 1 φ x‖ ≤ C * holderNorm1 f α φ ∧
        ‖fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x‖ ≤ C * holderNorm1 f α φ := by
  sorry

end RoughSurfaceScattering
