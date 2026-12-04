-- Prove2me | Theorems.hex_c0.hex_c5.Thm_RoughSurfaceScattering_upper_potential_cauchy_zero
-- name    : RoughSurfaceScattering.upper_potential_cauchy_zero
-- status  : Open
-- author  : @もち
-- created : 2026-12-03T16:58:04.604752+00:00
-- url     : https://prove2.me/theorems/c0c5b2b7-a984-506c-aedc-2976247e9526
-- title:
--   Vanishing Cauchy data of the upper potential on the lower impedance line
-- statement:
--   Under the scatterer conditions, with $0<\alpha<1$, $h_-<\inf f$, $h_+>\sup f$, $\varphi\in BC^{1,\alpha}(\Gamma)$ and $\psi\in BC^{0,\alpha}(\Gamma)$, suppose $\mathcal D^+\varphi+\mathcal S^+\psi=0$ in $D^+$ and $\mathcal D^-\varphi+\mathcal S^-\psi=0$ in $D^-$. Then $v_+=\mathcal D^+\varphi+\mathcal S^+\psi$ is $C^2$ and solves $\Delta v_++k_+^2v_+=0$ in the slab $\{h_-<x_2<\inf f\}$. Moreover, $v_+(x)\to0$ and $\partial_2v_+(x)\to0$ as $x$ tends, inside the slab, to any point of $\Gamma_{h_-}$.
--   *Proof (paper).*
--   1. The jump relations turn the two vanishing potentials into the homogeneous transmission problem (4.9).
--   2. The energy identity (4.10), the integration by parts (4.12) and the decay (4.11), (4.13) give $v_+=0$ on $\Gamma_{h_-}$, by the argument of [42, Lemma 4.6].
--   3. The impedance condition of $G^{+(I)}$ on $\Gamma_{h_-}$ then gives $\partial_2v_+=0$ there.
--   4. Regularity up to $\Gamma_{h_-}$ comes from [42, Lemma 4.1].
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, proof of Theorem 4.2, (4.8)-(4.13) and the conclusion 'v_+ = 0 and d_2 v_+ = 0 on Gamma_{h_-}, which indicates by Holmgren's uniqueness theorem ...', with [42, Lemmas 4.1-4.6].

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

/-- Proof of Theorem 4.2, (4.8)–(4.13): if both ansatz potentials vanish, then the upper potential
`v₊ = 𝒟⁺φ + 𝒮⁺ψ` solves the Helmholtz equation in the slab `h₋ < x₂ < inf f` and its Cauchy data
`(v₊, ∂₂v₊)` vanish on `Γ_{h₋}`. -/
theorem upper_potential_cauchy_zero (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ)
    (hhm : hm < finf f) (hhp : fsup f < hp)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ)
    (hzp : ∀ x ∈ Dplus f, doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x = 0)
    (hzm : ∀ x ∈ Dminus f, doubleLayer f km hp (-1) φ x + singleLayer f km hp (-1) ψ x = 0) :
    ContDiffOn ℝ 2 (fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x)
        {x | hm < x 1 ∧ x 1 < finf f} ∧
      IsHelmholtzOn {x | hm < x 1 ∧ x 1 < finf f} kp
        (fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x) ∧
      (∀ t : ℝ, Tendsto (fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x)
        (𝓝[{x | hm < x 1 ∧ x 1 < finf f}] (pt t hm)) (𝓝 0)) ∧
      (∀ t : ℝ, Tendsto (fun x => fderiv ℝ
          (fun y => doubleLayer f kp hm 1 φ y + singleLayer f kp hm 1 ψ y) x (pt 0 1))
        (𝓝[{x | hm < x 1 ∧ x 1 < finf f}] (pt t hm)) (𝓝 0)) := by
  sorry

end RoughSurfaceScattering
