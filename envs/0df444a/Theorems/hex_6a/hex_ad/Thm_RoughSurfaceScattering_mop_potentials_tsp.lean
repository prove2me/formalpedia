-- Prove2me | Theorems.hex_6a.hex_ad.Thm_RoughSurfaceScattering_mop_potentials_tsp
-- name    : RoughSurfaceScattering.mop_potentials_tsp
-- status  : Open
-- author  : @もち
-- created : 2026-12-03T07:43:21.275342+00:00
-- url     : https://prove2.me/theorems/6aad44d0-c8e7-538c-b50f-d07a9b6b0e97
-- title:
--   Layer potentials of a null vector of M solve the homogeneous TSP
-- statement:
--   Under (2.2), let $h_-<f^-\le f^+<h_+$, $0<\alpha<1$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$ with $M(\varphi,\psi)=0$, where $M$ is the operator of (4.3). Then the layer potentials (4.1)-(4.2),
--   $$u_+=\mathcal D^+_{k_+,h_-}\varphi+\mathcal S^+_{k_+,h_-}\psi,\qquad u_-=\mu^{-1}\big(\mathcal D^-_{k_-,h_+}\varphi+\mathcal S^-_{k_-,h_+}\psi\big),$$
--   solve the TSP with zero data $g_1=g_2=0$: they have the regularity of the TSP, solve the Helmholtz equations, are bounded, satisfy the UPRC/DPRC, and by the jump relations their transmission data equal $M(\varphi,\psi)=0$.
--   This is the reduction "TSP $\Leftrightarrow M\chi=G$" stated before (4.3) and used at the start of the proof of Theorem 4.2.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4, proof of Theorem 4.2 (first step: [42, Lemmas 4.1-4.4] and Lemma 4.1 applied to the representation (4.1)-(4.2)).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- [42, Lemmas 4.1-4.4] as used in the proof of Theorem 4.2: if `M(φ, ψ) = 0` with
`φ ∈ BC^{1,α}(Γ)`, `ψ ∈ BC^{0,α}(Γ)`, then the layer potentials (4.1)-(4.2)
`u₊ = 𝒟⁺φ + 𝒮⁺ψ`, `u₋ = μ⁻¹(𝒟⁻φ + 𝒮⁻ψ)` solve the homogeneous TSP. -/
theorem mop_potentials_tsp (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ)
    (hhm : hm < finf f) (hhp : fsup f < hp)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ)
    (h0 : Mop f kp km μ hm hp φ ψ = (fun _ => 0, fun _ => 0)) :
    IsTSPSolution f kp km μ (fun _ => 0) (fun _ => 0)
      (fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x)
      (fun x => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x + singleLayer f km hp (-1) ψ x)) := by
  sorry

end RoughSurfaceScattering
