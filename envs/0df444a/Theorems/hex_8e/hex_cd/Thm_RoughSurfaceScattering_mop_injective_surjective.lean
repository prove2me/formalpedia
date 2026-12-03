-- Prove2me | Theorems.hex_8e.hex_cd.Thm_RoughSurfaceScattering_mop_injective_surjective
-- name    : RoughSurfaceScattering.mop_injective_surjective
-- status  : Open
-- author  : @もち
-- created : 2026-12-03T06:43:55.057544+00:00
-- url     : https://prove2.me/theorems/8ecd325f-5e30-5844-9eba-3b616c096e17
-- title:
--   Injectivity of M implies solvability (Fredholm theory on rough curves)
-- statement:
--   Under (2.2), for $h_-<f^-\le f^+<h_+$ and $0<\alpha<1$: if the operator $M$ of (4.3) is injective on $BC^{1,\alpha}(\Gamma)\times BC^{0,\alpha}(\Gamma)$, then for every $(g_1,g_2)\in BC^{1,\alpha}(\Gamma)\times BC^{0,\alpha}(\Gamma)$ there is $(\varphi,\psi)$ in the same space with $M(\varphi,\psi)=(g_1,g_2)$.
--   This is the Fredholm-type alternative for integral operators on unbounded rough curves used in the paper (from [42, §4.3]). $M$ is a compact-type perturbation of an invertible operator in the strict topology, so injectivity implies surjectivity, and the regularity of Lemma 4.1 gives the Hölder classes.
-- source:
--   C. Wu and J. Yang, arXiv:2406.06129v2, Section 4 (proof of Theorem 4.3), quoting [42] (Thomas-Chandler-Wilde-Zhang type integral equation theory on unbounded curves, Section 4.3): injectivity of M on BC^{1,α}×BC^{0,α} implies bijectivity.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- [42, Section 4.3] (Fredholm theory on unbounded curves): if the operator `M` of (4.3) is
injective on `BC^{1,α}(Γ) × BC^{0,α}(Γ)`, then it maps this space onto `BC^{1,α}(Γ) × BC^{0,α}(Γ)`. -/
theorem mop_injective_surjective (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ) (hhm : hm < finf f)
    (hhp : fsup f < hp)
    (hinj : ∀ φ ψ : ℝ → ℂ, IsBC1AlphaGam f α φ → IsBC0AlphaGam f α ψ →
      Mop f kp km μ hm hp φ ψ = (fun _ => 0, fun _ => 0) → (∀ s, φ s = 0) ∧ ∀ s, ψ s = 0)
    (g1 g2 : ℝ → ℂ) (hg1 : IsBC1AlphaGam f α g1) (hg2 : IsBC0AlphaGam f α g2) :
    ∃ φ ψ : ℝ → ℂ, IsBC1AlphaGam f α φ ∧ IsBC0AlphaGam f α ψ ∧
      Mop f kp km μ hm hp φ ψ = (g1, g2) := by sorry

end RoughSurfaceScattering
