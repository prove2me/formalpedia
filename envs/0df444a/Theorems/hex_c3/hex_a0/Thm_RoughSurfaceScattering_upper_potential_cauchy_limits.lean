-- Prove2me | Theorems.hex_c3.hex_a0.Thm_RoughSurfaceScattering_upper_potential_cauchy_limits
-- name    : RoughSurfaceScattering.upper_potential_cauchy_limits
-- status  : Open
-- author  : @もち
-- created : 2026-12-04T00:33:43.009691+00:00
-- url     : https://prove2.me/theorems/c3a09781-4057-5a50-9fab-c35283b5b1bb
-- title:
--   Vanishing Cauchy data of the upper potential on the impedance line
-- statement:
--   Assume the setting of Theorem 4.2: $(k_+,k_-,\mu)$ satisfy the parameter condition, $h_-<\inf f$, $\sup f<h_+$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$. Let $v_+=\mathcal D^+\varphi+\mathcal S^+\psi$, built with $G_{k_+}^{+(I)}(\cdot,\cdot;h_-)$. Suppose $v_+=0$ in $D^+$ and $\mathcal D^-\varphi+\mathcal S^-\psi=0$ in $D^-$. Then, as $x\to(t,h_-)$ within the slab $\{h_-<x_2<\inf f\}$, both $v_+(x)\to0$ and $\partial_2v_+(x)\to0$, for every $t\in\mathbb R$.
--   *Proof sketch.* This follows the proof of Theorem 4.2 in the paper.
--   1. From $v_+=0$ in $D^+$ and the jump relations, the boundary values of $v_+$ from $D^-$ are $-\varphi$ and $\partial_{n'}v_+|_-=\psi$. The vanishing of the lower potential gives, via its jump relations, a relation between these and $(\varphi,\psi)$. The transmission structure (parameter condition) then forces the Cauchy data of $v_+$ on $\Gamma$ from below to match those of a radiating solution that is zero.
--   2. In the slab, $v_+$ is a Helmholtz solution satisfying the impedance condition on $\Gamma_{h_-}$ inherited from $G^{+(I)}$, together with the bounds of Section 4.
--   3. Uniqueness for the resulting impedance problem gives $v_+=0$ near $\Gamma_{h_-}$, so its Cauchy data there vanish.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, proof of Theorem 4.2 ('v_+ = 0 and d_2 v_+ = 0 on Gamma_{h_-}, which indicates by Holmgren's uniqueness theorem ...'); jump relations [42, Lemma 4.1] and the impedance boundary condition of G_k^{+(I)}(.,.;h_-) on Gamma_{h_-} (Section 2, p. 7).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem upper_potential_cauchy_limits (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ)
    (hhm : hm < finf f) (hhp : fsup f < hp)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ)
    (hzp : ∀ x ∈ Dplus f, doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x = 0)
    (hzm : ∀ x ∈ Dminus f, doubleLayer f km hp (-1) φ x + singleLayer f km hp (-1) ψ x = 0) :
      (∀ t : ℝ, Tendsto (fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x)
        (𝓝[{x | hm < x 1 ∧ x 1 < finf f}] (pt t hm)) (𝓝 0)) ∧
      (∀ t : ℝ, Tendsto (fun x => fderiv ℝ
          (fun y => doubleLayer f kp hm 1 φ y + singleLayer f kp hm 1 ψ y) x (pt 0 1))
        (𝓝[{x | hm < x 1 ∧ x 1 < finf f}] (pt t hm)) (𝓝 0)) := by
  sorry

end RoughSurfaceScattering
