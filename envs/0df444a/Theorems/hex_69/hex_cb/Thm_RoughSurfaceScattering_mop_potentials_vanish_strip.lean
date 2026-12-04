-- Prove2me | Theorems.hex_69.hex_cb.Thm_RoughSurfaceScattering_mop_potentials_vanish_strip
-- name    : RoughSurfaceScattering.mop_potentials_vanish_strip
-- status  : Open
-- author  : @もち
-- created : 2026-12-03T13:58:47.455685+00:00
-- url     : https://prove2.me/theorems/69cbcc47-a8d4-567c-b205-40cee7a10313
-- title:
--   Vanishing potentials vanish across Γ (proof of Theorem 4.2)
-- statement:
--   Assume (2.2), $0<\alpha<1$, $h_-<\inf f$, $h_+>\sup f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$. If $u_+=\mathcal D^+\varphi+\mathcal S^+\psi=0$ in $D^+$ and $\mathcal D^-\varphi+\mathcal S^-\psi=0$ in $D^-$, then $\mathcal D^+\varphi+\mathcal S^+\psi=0$ also in the strip $D^-\cap\{x_2>h_-\}$.
--   *Proof (paper).* By the jump relations (4.6)-(4.8), $v_-=-\mu u_-$ in $D^+_{h_+}$ and $v_+=u_+$ in $D^-_{h_-}$ solve the homogeneous transmission problem (4.9), with impedance conditions on $\Gamma_{h_\pm}$ inherited from the Green's functions. Green's formula (4.10) gives $L^2$ traces on $\Gamma_{h_\pm}$ and decay (4.11); the Rellich-type identities (4.12)-(4.14) then force $v_\pm=0$.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, proof of Theorem 4.2, (4.8)-(4.14) (auxiliary transmission problem (4.9) with impedance conditions, Green's formula).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Proof of Theorem 4.2, (4.8)-(4.14): if the potentials (4.1)-(4.2) with densities
`φ ∈ BC^{1,α}(Γ)`, `ψ ∈ BC^{0,α}(Γ)` vanish in `D^+` and `D^-` respectively, then the functions
`v₋ = -μu₋` in `D^+_{h₊}` and `v₊ = u₊` in `D^-_{h₋}` solve the homogeneous transmission problem
(4.9) with impedance conditions on `Γ_{h±}`; Green's formula (4.10)-(4.14) gives `v_± = 0`.
In particular `𝒟⁺φ + 𝒮⁺ψ` vanishes in the strip `D^- ∩ {x₂ > h₋}`. -/
theorem mop_potentials_vanish_strip (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ)
    (hhm : hm < finf f) (hhp : fsup f < hp)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ)
    (hzp : ∀ x ∈ Dplus f, doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x = 0)
    (hzm : ∀ x ∈ Dminus f, doubleLayer f km hp (-1) φ x + singleLayer f km hp (-1) ψ x = 0) :
    ∀ x ∈ Dminus f, hm < x 1 → doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x = 0 := by
  sorry

end RoughSurfaceScattering
