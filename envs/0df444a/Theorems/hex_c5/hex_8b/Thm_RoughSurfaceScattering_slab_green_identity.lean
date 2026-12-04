-- Prove2me | Theorems.hex_c5.hex_8b.Thm_RoughSurfaceScattering_slab_green_identity
-- name    : RoughSurfaceScattering.slab_green_identity
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T05:08:03.206044+00:00
-- url     : https://prove2.me/theorems/c58b329a-4e04-5637-895e-a373d11fc81c
-- title:
--   Green's second identity on a half-plane cut of a slab for a Helmholtz solution against a test function
-- statement:
--   Let $c<e<d$ and $k\in\mathbb R$. Let $v\in C^2$ solve $\Delta v+k^2v=0$ in the slab $\{c<x_2<d\}$, and let $\varphi$ be smooth and compactly supported with $\operatorname{supp}\varphi\subseteq\{x_2<d\}$. Then
--   $$\int_{\{x_2>e\}}v\,(\Delta\varphi+k^2\varphi)\,dx=\int_{\mathbb R}\Big(\varphi\,\partial_{x_2}v-v\,\partial_{x_2}\varphi\Big)(t,e)\,dt.$$
--
--   This is Green's second identity on the region $\{x_2>e\}$, whose outward normal on the boundary line $\{x_2=e\}$ is $-e_2$. Here $v$ is $C^2$ up to that line and $\varphi$ vanishes near the rest of the boundary. It is the fixed-height identity behind the weak formulation of the zero extension in `helmholtz_zero_extension_weak_identity`.
--
--   *Proof sketch.*
--   1. Choose $R$ with $\operatorname{supp}\varphi\subseteq\{|x_1|<R,\ x_2<d-\delta\}$, and apply the divergence theorem on the rectangle $[-R,R]\times[e,d-\delta/2]$. Mathlib's `integral2_divergence_prod_of_hasFDerivWithinAt_off_countable` applies, as does the project's Proved `divergence_halfdisc` after a reflection. Use the $C^1$ field
--   $$(P,Q)=\big(v\,\partial_1\varphi-\varphi\,\partial_1v,\ v\,\partial_2\varphi-\varphi\,\partial_2v\big).$$
--   2. Its divergence is $v\Delta\varphi-\varphi\Delta v=v(\Delta\varphi+k^2\varphi)$.
--   3. The field vanishes on the top and side edges, because $\varphi$ and $\nabla\varphi$ vanish there. The bottom edge, with outward normal $-e_2$, contributes $\int(\varphi\partial_2v-v\partial_2\varphi)(t,e)\,dt$.
-- source:
--   D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thm. 2.1 (Green's second identity); L. C. Evans, Partial Differential Equations, Appendix C.2 (Gauss-Green theorem); C. Wu and J. Yang, arXiv:2406.06129v2, proof of Theorem 4.4.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem slab_green_identity (k : ℝ) (c d : ℝ) (v : R2 → ℂ)
    (hv : ContDiffOn ℝ 2 v {x | c < x 1 ∧ x 1 < d})
    (hH : IsHelmholtzOn {x | c < x 1 ∧ x 1 < d} k v)
    (φ : R2 → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφd : tsupport φ ⊆ {x | x 1 < d}) (e : ℝ) (hce : c < e) (hed : e < d) :
    ∫ x in {x : R2 | e < x 1}, v x * (Laplacian.laplacian φ x + ((k : ℂ) ^ 2) * φ x) =
      ∫ t : ℝ, (φ (pt t e) * fderiv ℝ v (pt t e) (pt 0 1) -
        v (pt t e) * fderiv ℝ φ (pt t e) (pt 0 1)) := by
  sorry

end RoughSurfaceScattering
