-- Prove2me | Theorems.hex_5e.hex_a7.Thm_RoughSurfaceScattering_layer_ansatz_tsp
-- name    : RoughSurfaceScattering.layer_ansatz_tsp
-- status  : Disproved
-- author  : @もち
-- created : 2026-11-27T07:09:41.659074+00:00
-- url     : https://prove2.me/theorems/5ea71655-e30e-4a65-a504-1b8a4fa76014
-- title:
--   The layer-potential ansatz (4.1)-(4.2) solves the TSP when $M\chi=G$
-- statement:
--   Under the hypotheses of Theorem 4.3, suppose $\varphi\in BC^{1,\alpha}(\Gamma)$ and $\psi\in BC^{0,\alpha}(\Gamma)$ solve $M\chi=(g_1,g_2)$. Then
--   $$u_+=\mathcal D^+_{k_+,h_-}\varphi+\mathcal S^+_{k_+,h_-}\psi,\qquad u_-=\mu^{-1}\big(\mathcal D^-_{k_-,h_+}\varphi+\mathcal S^-_{k_-,h_+}\psi\big)$$
--   solve the TSP with data $(g_1,g_2)$.
--   *Proof (paper, [42, Lemmas 4.1-4.4]).* The impedance Green's functions solve the Helmholtz equation and satisfy the radiation conditions in the respective half planes, so the potentials are $C^2$, satisfy the UPRC/DPRC and are bounded. The jump relations for $\mathcal D,\mathcal S$ and their normal derivatives on $\Gamma$ turn the transmission conditions into exactly the two rows of $M\chi=G$. The Hölder regularity of the densities gives $BC^1$ regularity up to $\Gamma$ in the strips.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4, eqs. (4.1)-(4.4), Lemma 4.1, Theorem 4.2 and Theorem 4.3, PDF pp. 14-17 ("by [42, Lemma 4.1-4.4] we can equivalently reduce the TSP to the system (4.3)").

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

theorem layer_ansatz_tsp (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ)
    (hhm : hm < finf f) (hhp : fsup f < hp) (g1 g2 φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ)
    (hM : Mop f kp km μ hm hp φ ψ = (g1, g2)) :
    IsTSPSolution f kp km μ g1 g2
      (fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x)
      (fun x => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x + singleLayer f km hp (-1) ψ x)) := by sorry

end RoughSurfaceScattering
