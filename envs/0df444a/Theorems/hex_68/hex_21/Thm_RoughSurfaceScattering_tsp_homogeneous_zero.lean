-- Prove2me | Theorems.hex_68.hex_21.Thm_RoughSurfaceScattering_tsp_homogeneous_zero
-- name    : RoughSurfaceScattering.tsp_homogeneous_zero
-- status  : Open
-- author  : @もち
-- created : 2026-12-03T06:11:46.302441+00:00
-- url     : https://prove2.me/theorems/68217938-cc33-5095-94f8-f15872e1baa0
-- title:
--   Uniqueness for the homogeneous transmission problem (Theorem 3.3)
-- statement:
--   Assume $(\mu-1)(k_+^2-k_-^2\mu)\ge0$ and $k_+^2\ne k_-^2\mu$. Let $w_\pm\in C^2(D^\pm)$ be such that:
--   - $w_\pm\in BC^1$ on the strips between $\Gamma$ and $\Gamma_{h_\pm}$, and $\Delta w_\pm+k_\pm^2w_\pm=0$ in $D^\pm$;
--   - the transmission conditions are homogeneous: $w_+-w_-=0$ and $\partial_nw_+-\mu\,\partial_nw_-=0$ on $\Gamma$;
--   - $\sup_{|x_2|\ge1}|x_2|^\beta|w_\pm|<\infty$ for some $\beta$;
--   - $w_+$ satisfies the UPRC and $w_-$ the DPRC.
--
--   Then $w_\pm=0$ in $D^\pm$.
--
--   This is Theorem 3.3 of the paper; the growth condition is imposed only at infinity, as in the paper. *Proof (paper).* Apply Green's first theorem in $D^\pm_{h_\pm}(A)$ and use the bounds of Lemma 3.1 for UPRC/DPRC solutions on $\Gamma_{h_\pm}$. The resulting Rellich-type inequality, together with Lemma 3.2 and the sign condition on $(\mu-1)(k_+^2-k_-^2\mu)$, gives $u_\pm|_\Gamma\in L^2$ and then $u_\pm=0$ as in [42, Thm 3.1, Steps 5-7].
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Theorem 3.3 (uniqueness of the TSP), pp. 9-12, using Lemmas 2.6, 3.1, 3.2.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Theorem 3.3 of the paper: a solution of the homogeneous TSP vanishes. The growth condition is
required only for `|x₂| ≥ 1` (growth at infinity). -/
theorem tsp_homogeneous_zero (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (wp wm : R2 → ℂ) (hp hm : ℝ) (Dwp Dwm : R2 → (R2 →L[ℝ] ℂ))
    (hhp : fsup f < hp) (hhm : hm < finf f)
    (hcp : ContDiffOn ℝ 2 wp (Dplus f)) (hcm : ContDiffOn ℝ 2 wm (Dminus f))
    (hbp : IsBC1On (stripPlus f hp) wp Dwp) (hbm : IsBC1On (stripMinus f hm) wm Dwm)
    (hHp : IsHelmholtzOn (Dplus f) kp wp) (hHm : IsHelmholtzOn (Dminus f) km wm)
    (ht1 : ∀ s, wp (gpt f s) - wm (gpt f s) = 0)
    (ht2 : ∀ s, Dwp (gpt f s) (normal f s) - (μ : ℂ) * Dwm (gpt f s) (normal f s) = 0)
    (hgr : ∃ β C : ℝ, (∀ x ∈ Dplus f, 1 ≤ |x 1| → |x 1| ^ β * ‖wp x‖ ≤ C) ∧
      ∀ x ∈ Dminus f, 1 ≤ |x 1| → |x 1| ^ β * ‖wm x‖ ≤ C)
    (hup : IsUPRC (Dplus f) kp wp) (hdm : IsDPRC (Dminus f) km wm) :
    (∀ x ∈ Dplus f, wp x = 0) ∧ ∀ x ∈ Dminus f, wm x = 0 := by sorry

end RoughSurfaceScattering
