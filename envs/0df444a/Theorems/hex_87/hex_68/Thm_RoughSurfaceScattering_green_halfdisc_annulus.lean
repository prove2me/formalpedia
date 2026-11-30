-- Prove2me | Theorems.hex_87.hex_68.Thm_RoughSurfaceScattering_green_halfdisc_annulus
-- name    : RoughSurfaceScattering.green_halfdisc_annulus
-- status  : Proved
-- author  : @もち
-- created : 2026-11-27T14:32:21.727488+00:00
-- url     : https://prove2.me/theorems/87681bac-9db3-4ff4-8d8c-ace1b9d69418
-- title:
--   Green's second identity on a half-disc with a small disc removed
-- statement:
--   Let $v,w\in C^2(O)$ solve $\Delta u+k^2u=0$ on an open set $O$ containing $\overline\Omega$, where $\Omega=\{|y-(0,h)|<R,\ y_2<h,\ |y-x|>\varepsilon\}$ and $\overline{B_\varepsilon(x)}\subset\{y_2<h\}\cap B_R((0,h))$. Then
--   $$\int_{-R}^R(v\partial_2w-w\partial_2v)(t,h)\,dt+\int_{-\pi}^0(v\partial_rw-w\partial_rv)R\,d\varphi-\int_0^{2\pi}(v\partial_\rho w-w\partial_\rho v)\varepsilon\,d\psi=0 .$$
--   *Proof idea.* This is the divergence theorem for $v\nabla w-w\nabla v$, whose divergence is $v\Delta w-w\Delta v=0$, on $\Omega$. The three boundary pieces are the segment of $\Gamma_h$ (outward normal $e_2$), the lower arc (outward normal radial) and the inner circle (outward normal $-\hat\rho$).
-- source:
--   Green's second identity and the representation formula (Colton–Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thm 2.1); used for Lemma 2.4 of C. Wu and J. Yang, arXiv:2406.06129v2.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Green's second identity on the half-disc `{|y - (0,h)| < R, y₂ < h}` with the disc
`B_ε(x)` removed, for two solutions of the Helmholtz equation. -/
theorem green_halfdisc_annulus (k : ℝ) (h : ℝ) (O : Set R2) (hO : IsOpen O)
    (v w : R2 → ℂ) (hv : ContDiffOn ℝ 2 v O) (hw : ContDiffOn ℝ 2 w O)
    (hvH : IsHelmholtzOn O k v) (hwH : IsHelmholtzOn O k w)
    (x : R2) (R ε : ℝ) (hε : 0 < ε) (hεx : ε < h - x 1) (hxR : ‖x - pt 0 h‖ + ε < R)
    (hcl : {y : R2 | ‖y - pt 0 h‖ ≤ R ∧ y 1 ≤ h ∧ ε ≤ ‖y - x‖} ⊆ O) :
    (∫ t in (-R)..R, (v (pt t h) * fderiv ℝ w (pt t h) (pt 0 1) -
        w (pt t h) * fderiv ℝ v (pt t h) (pt 0 1))) +
      (∫ φ in (-Real.pi)..0,
        (v (pt (R * Real.cos φ) (h + R * Real.sin φ)) *
            fderiv ℝ w (pt (R * Real.cos φ) (h + R * Real.sin φ)) (pt (Real.cos φ) (Real.sin φ)) -
          w (pt (R * Real.cos φ) (h + R * Real.sin φ)) *
            fderiv ℝ v (pt (R * Real.cos φ) (h + R * Real.sin φ)) (pt (Real.cos φ) (Real.sin φ))) * R) -
      (∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (v (x + pt (ε * Real.cos ψ) (ε * Real.sin ψ)) *
            fderiv ℝ w (x + pt (ε * Real.cos ψ) (ε * Real.sin ψ)) (pt (Real.cos ψ) (Real.sin ψ)) -
          w (x + pt (ε * Real.cos ψ) (ε * Real.sin ψ)) *
            fderiv ℝ v (x + pt (ε * Real.cos ψ) (ε * Real.sin ψ)) (pt (Real.cos ψ) (Real.sin ψ))) * ε) =
      0 := by sorry

end RoughSurfaceScattering
