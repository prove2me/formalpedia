-- Prove2me | Theorems.hex_8b.hex_c1.Thm_RoughSurfaceScattering_upper_potential_vanish_open
-- name    : RoughSurfaceScattering.upper_potential_vanish_open
-- status  : Open
-- author  : @もち
-- created : 2026-12-03T15:00:10.900612+00:00
-- url     : https://prove2.me/theorems/8bc1611f-2718-5739-a22b-e72939fb6174
-- title:
--   Vanishing of the upper potential on an open subset of the lower strip
-- statement:
--   Under the scatterer conditions, with $0<\alpha<1$, $h_-<\inf f$, $h_+>\sup f$, $\varphi\in BC^{1,\alpha}(\Gamma)$ and $\psi\in BC^{0,\alpha}(\Gamma)$, suppose $\mathcal D^+\varphi+\mathcal S^+\psi=0$ in $D^+$ and $\mathcal D^-\varphi+\mathcal S^-\psi=0$ in $D^-$. Then there is a nonempty open set $V\subseteq D^-\cap U_{h_-}^+$ on which $\mathcal D^+\varphi+\mathcal S^+\psi=0$.
--   *Proof (paper).*
--   1. With $v_+=u_+$ in $D^-\cap U_{h_-}^+$ and $v_-=-\mu u_-$ above $\Gamma$, the jump relations give the transmission problem (4.9).
--   2. The energy identity (4.10) and the integration by parts (4.12) yield $v_+|_{\Gamma_{h_-}}\in L^2$ and decay (4.11), (4.13). The argument of [42, Lemma 4.6] then gives $v_\pm\to0$ at infinity, hence $v_+=0$ on $\Gamma_{h_-}$.
--   3. The impedance condition gives $\partial_2v_+=0$ on $\Gamma_{h_-}$.
--   4. Holmgren's theorem makes $v_+$ vanish in a neighbourhood of $\Gamma_{h_-}$ inside the strip.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, proof of Theorem 4.2, (4.8)-(4.13) and the conclusion 'v_+ = 0 and d_2 v_+ = 0 on Gamma_{h_-}, which indicates by Holmgren's uniqueness theorem ...'.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Theorem 4.2 (proof, (4.8)–(4.13) and Holmgren): if both layer potentials vanish on their own
sides (`𝒟⁺φ + 𝒮⁺ψ = 0` in `D^+` and `𝒟⁻φ + 𝒮⁻ψ = 0` in `D^-`), then the energy identity (4.10)
and the decay argument force `v₊ = u₊` and `∂₂v₊` to vanish on `Γ_{h₋}`. By Holmgren's theorem,
`u₊` therefore vanishes on a nonempty open subset of the strip `D^- ∩ U_{h₋}^+`. -/
theorem upper_potential_vanish_open (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ)
    (hhm : hm < finf f) (hhp : fsup f < hp)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ)
    (hzp : ∀ x ∈ Dplus f, doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x = 0)
    (hzm : ∀ x ∈ Dminus f, doubleLayer f km hp (-1) φ x + singleLayer f km hp (-1) ψ x = 0) :
    ∃ V : Set R2, IsOpen V ∧ V.Nonempty ∧ V ⊆ Dminus f ∩ {x | hm < x 1} ∧
      ∀ x ∈ V, doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x = 0 := by
  sorry

end RoughSurfaceScattering
