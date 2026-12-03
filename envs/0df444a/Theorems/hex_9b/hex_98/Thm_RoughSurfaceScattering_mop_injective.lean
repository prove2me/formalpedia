-- Prove2me | Theorems.hex_9b.hex_98.Thm_RoughSurfaceScattering_mop_injective
-- name    : RoughSurfaceScattering.mop_injective
-- status  : Open
-- author  : @もち
-- created : 2026-12-03T06:43:55.554735+00:00
-- url     : https://prove2.me/theorems/9b986984-64c0-5f1d-a07d-889afa8bb026
-- title:
--   Injectivity of the boundary integral operator M (Theorem 4.2)
-- statement:
--   Under (2.2), for $h_-<f^-\le f^+<h_+$ and $0<\alpha<1$: if $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$ and $M(\varphi,\psi)=0$, where $M$ is the operator of (4.3), then $\varphi=\psi=0$.
--   *Proof (paper).* With $M\chi=0$, the layer-potential pair (4.1)-(4.2) solves the homogeneous TSP and vanishes by Theorem 3.3. The potentials in the complementary domains then solve impedance problems in $U^\pm_{h_\mp}$ and vanish as well. The jump relations give $\varphi=\psi=0$.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Theorem 4.2 (injectivity of M), Section 4, pp. 13-16.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Theorem 4.2 of the paper: the boundary integral operator `M` of (4.3) is injective on
`BC^{1,α}(Γ) × BC^{0,α}(Γ)`. -/
theorem mop_injective (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ) (hpar : ParamCond kp km μ)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ) (hhm : hm < finf f) (hhp : fsup f < hp)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ)
    (h0 : Mop f kp km μ hm hp φ ψ = (fun _ => 0, fun _ => 0)) :
    (∀ s, φ s = 0) ∧ ∀ s, ψ s = 0 := by sorry

end RoughSurfaceScattering
