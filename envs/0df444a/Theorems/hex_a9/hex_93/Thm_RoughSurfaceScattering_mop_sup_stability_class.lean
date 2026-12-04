-- Prove2me | Theorems.hex_a9.hex_93.Thm_RoughSurfaceScattering_mop_sup_stability_class
-- name    : RoughSurfaceScattering.mop_sup_stability_class
-- status  : Open
-- author  : @もち
-- created : 2026-12-04T08:46:48.961966+00:00
-- url     : https://prove2.me/theorems/a99349d2-d5fa-59ba-98c3-dd2baf5c3845
-- title:
--   Sup-norm stability of the TSP boundary integral operator from injectivity on the surface class
-- statement:
--   Let $f\in BC^{1,1}$ with $h_-<\inf f\le\sup f<h_+$, let $k_\pm,\mu$ satisfy `ParamCond`, and let $0<\alpha<1$. Assume that the operator $M_g$ (`Mop g`) is injective on $BC^{1,\alpha}\times BC^{0,\alpha}$ for **every** $g\in BC^{1,1}$ with $h_-<\inf g$ and $\sup g<h_+$. Then
--   $$\|\varphi\|_\infty+\|\psi\|_\infty\le C\big(\|(M_f(\varphi,\psi))_1\|_\infty+\|(M_f(\varphi,\psi))_2\|_\infty\big)$$
--   for all admissible $(\varphi,\psi)$.
--
--   This corrects the hypothesis of `mop_sup_stability`. That leaf assumes injectivity only for the single surface $f$, which the standard limit-operator proof cannot use. The parent recovers it from this child together with `mop_injective`, which holds for every admissible surface.
--
--   *Proof sketch (Chandler-Wilde–Zhang, Arens–Chandler-Wilde–Haseloh).*
--   1. If the estimate fails, take $(\varphi_n,\psi_n)$ with sup-norm 1 and $M_f(\varphi_n,\psi_n)\to0$.
--   2. Translate so that the sup is nearly attained near $s=0$. The translates $f_n=f(\cdot+t_n)$ have uniform $C^{1,1}$ bounds and $h_-<\inf f_n\le\sup f_n<h_+$, so a subsequence converges in $C^1_{loc}$ to some $g$ in the class.
--   3. The Hölder regularity estimate for $M$ (`mop_holder_regularity`) gives equicontinuity of the translated densities. A further subsequence converges locally uniformly.
--   4. The kernel decay $O((1+|s-t|)^{-3/2})$ lets the limit pass inside $M$, so $M_g(\varphi,\psi)=0$ with $(\varphi,\psi)\ne0$. This contradicts injectivity for $g$.
-- source:
--   S. N. Chandler-Wilde and B. Zhang, A uniqueness result for scattering by infinite rough surfaces, SIAM J. Appl. Math. 58 (1998); S. N. Chandler-Wilde, C. R. Ross and B. Zhang, Proc. R. Soc. Lond. A 455 (1999), Sec. 4 (Thm 4.x: injectivity on the class implies bounded invertibility); T. Arens, S. N. Chandler-Wilde and K. O. Haseloh, Solvability and spectral properties of integral equations on the real line II, J. Integral Eqns Appl. 15 (2003), Thm 3.x; C. Wu and J. Yang, arXiv:2406.06129v2, Sec. 4 (citing [42, Sec. 4.3]).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Sup-norm stability of `M` from injectivity on the whole surface class (limit-operator
argument, Chandler-Wilde & Zhang). -/
theorem mop_sup_stability_class (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ)
    (hhm : hm < finf f) (hhp : fsup f < hp)
    (hinj : ∀ g : ℝ → ℝ, IsBC1Alpha 1 g → hm < finf g → fsup g < hp →
      ∀ φ ψ : ℝ → ℂ, IsBC1AlphaGam g α φ → IsBC0AlphaGam g α ψ →
      Mop g kp km μ hm hp φ ψ = (fun _ => 0, fun _ => 0) → (∀ s, φ s = 0) ∧ ∀ s, ψ s = 0) :
    ∃ C : ℝ, ∀ φ ψ : ℝ → ℂ, IsBC1AlphaGam f α φ → IsBC0AlphaGam f α ψ →
      supNormGam φ + supNormGam ψ ≤
        C * (supNormGam (Mop f kp km μ hm hp φ ψ).1 + supNormGam (Mop f kp km μ hm hp φ ψ).2) := by
  sorry

end RoughSurfaceScattering
