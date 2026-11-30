-- Prove2me | Theorems.hex_4e.hex_23.Thm_RoughSurfaceScattering_halfdisc_arc_vanish
-- name    : RoughSurfaceScattering.halfdisc_arc_vanish
-- status  : Proved
-- author  : @もち
-- created : 2026-11-27T14:17:43.250352+00:00
-- url     : https://prove2.me/theorems/4e23560c-05d0-5b49-a865-a7f6754a5ad4
-- title:
--   The arc term in Green's representation vanishes for radiating solutions
-- statement:
--   Under the decay and Sommerfeld hypotheses on $v$ ($|v|,|\nabla v|=O(r^{-1/2})$ and $|\partial_rv-ikv|=O(r^{-3/2})$), the arc term $\int_{-\pi}^0(G\partial_rv-v\partial_rG)R\,d\varphi\to0$ as $R\to\infty$.
--   *Proof idea.* Write $G\partial_rv-v\partial_rG=G(\partial_rv-ikv)-v(\partial_rG-ikG)$. Both $G$ and $v$ are $O(R^{-1/2})$, and both satisfy the Sommerfeld condition with error $O(R^{-3/2})$; for $G$ this follows from `phi_sommerfeld` and `phi_decay`. The integrand is therefore $O(R^{-2})$, and multiplying by the length factor $R$ gives $O(R^{-1})\to0$. The change of centre between $z$ and $(0,h)$ only affects lower-order terms.
-- source:
--   C. Wu and J. Yang, arXiv:2406.06129v2, Lemma 2.4 ([22]); classical Green representation for radiating solutions (Colton–Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thm 2.4/2.5).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

theorem halfdisc_arc_vanish (k : ℝ) (hk : 0 < k) (h : ℝ) (z : R2) (hz : h < z 1)
    (v : R2 → ℂ) (hv : ContDiffOn ℝ 2 v {x | x 1 < z 1})
    (hH : IsHelmholtzOn {x | x 1 < z 1} k v)
    (hdec : ∃ C : ℝ, ∀ x : R2, x 1 ≤ h → 1 ≤ ‖x - z‖ →
      ‖v x‖ ≤ C * ‖x - z‖ ^ (-(1 / 2 : ℝ)) ∧
      ‖fderiv ℝ v x‖ ≤ C * ‖x - z‖ ^ (-(1 / 2 : ℝ)) ∧
      ‖fderiv ℝ v x (‖x - z‖⁻¹ • (x - z)) - Complex.I * k * v x‖ ≤ C * ‖x - z‖ ^ (-(3 / 2 : ℝ))) :
    ∀ x ∈ Uminus h, Filter.Tendsto (fun R : ℝ => ∫ φ in (-Real.pi)..0,
          ((Phi k x (pt (R * Real.cos φ) (h + R * Real.sin φ)) -
              Phi k x (refl h (pt (R * Real.cos φ) (h + R * Real.sin φ)))) *
            fderiv ℝ v (pt (R * Real.cos φ) (h + R * Real.sin φ)) (pt (Real.cos φ) (Real.sin φ)) -
          v (pt (R * Real.cos φ) (h + R * Real.sin φ)) *
            fderiv ℝ (fun y => Phi k x y - Phi k x (refl h y))
              (pt (R * Real.cos φ) (h + R * Real.sin φ)) (pt (Real.cos φ) (Real.sin φ))) * R) Filter.atTop (nhds 0) := by sorry

end RoughSurfaceScattering
