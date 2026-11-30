-- Prove2me | Theorems.hex_9c.hex_6e.Thm_RoughSurfaceScattering_halfplane_kernel_integrable
-- name    : RoughSurfaceScattering.halfplane_kernel_integrable
-- status  : Proved
-- author  : @もち
-- created : 2026-11-27T14:04:49.196264+00:00
-- url     : https://prove2.me/theorems/9c6ed870-e05a-4c12-b670-f956cc7f2520
-- title:
--   Integrability of the half-plane double-layer integrand along $\Gamma_h$
-- statement:
--   Under the same hypotheses, for $x\in U_h^-$ the function $t\mapsto\partial_{y_2}\Phi_k(x,(t,h))\,v(t,h)$ is integrable on $\mathbb R$.
--   *Proof idea.* By (2.4), $|\partial_{y_2}\Phi_k(x,y)|\le C|x_2-y_2|(|x-y|^{-2}+|x-y|^{-3/2})$, and $|v(t,h)|\le C|t|^{-1/2}$. The product is $O(|t|^{-2})$; it is continuous because $x\notin\Gamma_h$.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Lemma 2.4 (from [22], Chandler-Wilde & Zhang) and Remark 2.5: radiating solutions satisfy the DPRC with φ = v|Γ_h (existence of the integral (2.3), using bound (2.4)).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

theorem halfplane_kernel_integrable (k : ℝ) (hk : 0 < k) (h : ℝ) (z : R2) (hz : h < z 1)
    (v : R2 → ℂ) (hv : ContDiffOn ℝ 2 v {x | x 1 < z 1})
    (hH : IsHelmholtzOn {x | x 1 < z 1} k v)
    (hdec : ∃ C : ℝ, ∀ x : R2, x 1 ≤ h → 1 ≤ ‖x - z‖ →
      ‖v x‖ ≤ C * ‖x - z‖ ^ (-(1 / 2 : ℝ)) ∧
      ‖fderiv ℝ v x‖ ≤ C * ‖x - z‖ ^ (-(1 / 2 : ℝ)) ∧
      ‖fderiv ℝ v x (‖x - z‖⁻¹ • (x - z)) - Complex.I * k * v x‖ ≤ C * ‖x - z‖ ^ (-(3 / 2 : ℝ))) :
    ∀ x ∈ Uminus h, MeasureTheory.Integrable (fun t : ℝ => dPhi_dy2 k x (pt t h) * v (pt t h)) := by sorry

end RoughSurfaceScattering
