-- Prove2me | Theorems.hex_ab.hex_96.Thm_RoughSurfaceScattering_layer_ansatz_tsp_limits
-- name    : RoughSurfaceScattering.layer_ansatz_tsp_limits
-- status  : Open
-- author  : @もち
-- created : 2026-12-03T13:26:12.248153+00:00
-- url     : https://prove2.me/theorems/ab96d489-f15f-5732-99bc-e99c821284dc
-- title:
--   The layer-potential ansatz solves the TSP (Theorem 4.3, with boundary limits)
-- statement:
--   Assume (2.2), $0<\alpha<1$, $h_-<\inf f$, $h_+>\sup f$, and let $(\varphi,\psi)\in BC^{1,\alpha}(\Gamma)\times BC^{0,\alpha}(\Gamma)$ satisfy $M(\varphi,\psi)=(g_1,g_2)$. Define
--   $$u_+=\mathcal D^+\varphi+\mathcal S^+\psi\ \text{in }D^+,\qquad u_-=\mu^{-1}(\mathcal D^-\varphi+\mathcal S^-\psi)\ \text{in }D^-,$$
--   and on $\Gamma$ give $u_\pm$ their one-sided limits $u_+|_\Gamma=K^+\varphi+S^+\psi+\tfrac12\varphi$, $u_-|_\Gamma=\mu^{-1}(K^-\varphi+S^-\psi-\tfrac12\varphi)$ (jump relations for the double layer with normal $n'$ into $D^+$). Then $(u_+,u_-)$ solves the TSP with data $(g_1,g_2)$.
--
--   This corrects `layer_ansatz_tsp`, which used the direct values of the potentials on $\Gamma$ and is false as formalized (it misses the $\pm\varphi/2$ jumps).
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, proof of Theorem 4.3 (layer-potential ansatz (4.1)-(4.2)) with the jump relations of [42, Lemmas 4.1-4.4] (Zhang & Chandler-Wilde, integral equation methods for scattering by infinite rough surfaces).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Theorem 4.3 (via [42, Lemmas 4.1-4.4], jump relations): if `M(φ, ψ) = (g₁, g₂)` with
`φ ∈ BC^{1,α}(Γ)`, `ψ ∈ BC^{0,α}(Γ)`, then the layer potentials (4.1)-(4.2)
`u₊ = 𝒟⁺φ + 𝒮⁺ψ` in `D^+`, `u₋ = μ⁻¹(𝒟⁻φ + 𝒮⁻ψ)` in `D^-` solve the TSP with data `(g₁, g₂)`.
In `D^±` (i.e. `f(x₁) < x₂`, resp. `x₂ < f(x₁)`) the potentials are used as they are; on `Γ` the fields are given their one-sided limits: the double layer (normal `n'` into `D^+`)
jumps by `±φ/2`, so `u₊|_Γ = K⁺φ + S⁺ψ + φ/2` and `u₋|_Γ = μ⁻¹(K⁻φ + S⁻ψ - φ/2)`. -/
theorem layer_ansatz_tsp_limits (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ)
    (hhm : hm < finf f) (hhp : fsup f < hp) (g1 g2 φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ)
    (hM : Mop f kp km μ hm hp φ ψ = (g1, g2)) :
    IsTSPSolution f kp km μ g1 g2
      (fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x +
        (if f (x 0) < x 1 then 0 else φ (x 0) / 2))
      (fun x => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x + singleLayer f km hp (-1) ψ x +
        (if x 1 < f (x 0) then 0 else -(φ (x 0) / 2)))) := by
  sorry

end RoughSurfaceScattering
