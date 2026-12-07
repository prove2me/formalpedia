-- Prove2me | Theorems.hex_d6.hex_36.Thm_RoughSurfaceScattering_layer_ansatz_normal_limits
-- name    : RoughSurfaceScattering.layer_ansatz_normal_limits
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T14:22:28.318126+00:00
-- url     : https://prove2.me/theorems/d6363525-3854-5ab3-9c21-604cc29fe27e
-- title:
--   One-sided normal derivatives of the layer ansatz and the second row of M
-- statement:
--   Under the scatterer conditions on $(k_+,k_-,\mu)$, with $0<\alpha<1$, $h_-<\inf f$, $h_+>\sup f$, $\varphi\in BC^{1,\alpha}(\Gamma)$ and $\psi\in BC^{0,\alpha}(\Gamma)$, let $P_+=\mathcal D^+\varphi+\mathcal S^+\psi$ and $P_-=\mu^{-1}(\mathcal D^-\varphi+\mathcal S^-\psi)$. For every $x=(s,f(s))\in\Gamma$ there are $a,b\in\mathbb C$ with
--   $$\nabla P_+(z)\cdot n(x)\to a\ (z\to x,\ z\in D^+),\qquad \nabla P_-(z)\cdot n(x)\to b\ (z\to x,\ z\in D^-),$$
--   $$a-\mu b=\big((T^--T^+)\varphi+(K'^--K'^+)\psi+\psi\big)(s),$$
--   the second component of $M(\varphi,\psi)$.
--
--   *Proof (paper).* By the jump relations (4.20) ([42, Lemma 4.1]), $\partial_{n'}\mathcal D^\pm\varphi$ is continuous across $\Gamma$ with value $T^\pm\varphi$, and $\partial_{n'}\mathcal S^\pm\psi\to K'^\pm\psi\mp\psi/2$ from $D^\pm$, where $n'=-n$ points into $D^+$. Hence $a=-(T^+\varphi+K'^+\psi-\psi/2)$ and $\mu b=-(T^-\varphi+K'^-\psi+\psi/2)$, and subtracting gives the identity.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4: layer ansatz (4.15) for the TSP, Lemma 4.1 ([42, Lemma 4.4]) and the jump relations (4.19)-(4.20) of [42, Lemma 4.1] (Zhang & Chandler-Wilde).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

/-- Section 4 (jump relations (4.19)–(4.20) for the normal derivatives): at `x = (s, f(s)) ∈ Γ`
the normal derivatives `∂_n(𝒟⁺φ + 𝒮⁺ψ)` from `D^+` and `∂_n μ⁻¹(𝒟⁻φ + 𝒮⁻ψ)` from `D^-` have limits
`a`, `b` with `a - μ b = (T⁻ - T⁺)φ + (K'⁻ - K'⁺)ψ + ψ`, the second component of `M(φ, ψ)`. -/
theorem layer_ansatz_normal_limits (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ)
    (hhm : hm < finf f) (hhp : fsup f < hp) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (s : ℝ) :
    ∃ a b : ℂ,
      Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f kp hm 1 φ y + singleLayer f kp hm 1 ψ y) x
        (normal f s)) (𝓝[Dplus f] (gpt f s)) (𝓝 a) ∧
      Tendsto (fun x => fderiv ℝ (fun y => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ y +
        singleLayer f km hp (-1) ψ y)) x (normal f s)) (𝓝[Dminus f] (gpt f s)) (𝓝 b) ∧
      a - (μ : ℂ) * b = (Mop f kp km μ hm hp φ ψ).2 s := by
  sorry

end RoughSurfaceScattering
