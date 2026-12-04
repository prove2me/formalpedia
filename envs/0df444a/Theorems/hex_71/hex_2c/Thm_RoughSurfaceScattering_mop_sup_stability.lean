-- Prove2me | Theorems.hex_71.hex_2c.Thm_RoughSurfaceScattering_mop_sup_stability
-- name    : RoughSurfaceScattering.mop_sup_stability
-- status  : Open
-- author  : @もち
-- created : 2026-12-03T14:43:14.492182+00:00
-- url     : https://prove2.me/theorems/712cd4ab-aff8-5897-9301-dbb70981771c
-- title:
--   Injectivity of M implies a sup-norm stability estimate
-- statement:
--   Let the scatterer conditions hold, $0<\alpha<1$, $h_-<\inf f$, $h_+>\sup f$, and let $M$ be the boundary integral operator of (4.3). Suppose $M$ is injective on $BC^{1,\alpha}(\Gamma)\times BC^{0,\alpha}(\Gamma)$. Then there is $C$ such that for all $\varphi\in BC^{1,\alpha}(\Gamma)$ and $\psi\in BC^{0,\alpha}(\Gamma)$,
--   $$\|\varphi\|_{\infty,\Gamma}+\|\psi\|_{\infty,\Gamma}\le C\big(\|(M(\varphi,\psi))_1\|_{\infty,\Gamma}+\|(M(\varphi,\psi))_2\|_{\infty,\Gamma}\big).$$
--   *Proof (paper / [42, Sec. 4.3]).* By Lemma 4.1, a $BC$ solution of the homogeneous equation is Hölder, so injectivity on Hölder spaces gives injectivity on $[BC(\Gamma)]^2$. The generalized Fredholm theory for integral operators on unbounded curves in [42, Section 4.3] (limit operators and uniform injectivity over translates of $\Gamma$) then shows that $M$ is bijective, hence boundedly invertible, on $[BC(\Gamma)]^2$ (p. 17 of the paper).
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4, p. 14 ('by the known results in [42, Section 4.3], to show the existence of solution ... it suffices to prove that it has at most one solution') and p. 17 ('the integral operator M is bijective (hence boundedly invertible) in [BC(Gamma)]^2'); [42] = B. Zhang and S. N. Chandler-Wilde, Integral equation methods for scattering by infinite rough surfaces, Math. Methods Appl. Sci. 26 (2003), Section 4.3.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Section 4 ([42, Section 4.3], Chandler-Wilde & Zhang): if the boundary integral operator `M`
is injective, it is boundedly invertible on `[BC(Γ)]²`; in particular the sup norms of the
densities are controlled by the sup norms of `M(φ, ψ)`. -/
theorem mop_sup_stability (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ)
    (hhm : hm < finf f) (hhp : fsup f < hp)
    (hinj : ∀ φ ψ : ℝ → ℂ, IsBC1AlphaGam f α φ → IsBC0AlphaGam f α ψ →
      Mop f kp km μ hm hp φ ψ = (fun _ => 0, fun _ => 0) → (∀ s, φ s = 0) ∧ ∀ s, ψ s = 0) :
    ∃ C : ℝ, ∀ φ ψ : ℝ → ℂ, IsBC1AlphaGam f α φ → IsBC0AlphaGam f α ψ →
      supNormGam φ + supNormGam ψ ≤
        C * (supNormGam (Mop f kp km μ hm hp φ ψ).1 + supNormGam (Mop f kp km μ hm hp φ ψ).2) := by
  sorry

end RoughSurfaceScattering
