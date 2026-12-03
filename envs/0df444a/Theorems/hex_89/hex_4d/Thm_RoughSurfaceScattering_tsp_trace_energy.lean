-- Prove2me | Theorems.hex_89.hex_4d.Thm_RoughSurfaceScattering_tsp_trace_energy
-- name    : RoughSurfaceScattering.tsp_trace_energy
-- status  : Open
-- author  : @もち
-- created : 2026-12-03T07:49:06.710432+00:00
-- url     : https://prove2.me/theorems/894d42ca-0b56-5f16-b6e0-0c6847360db1
-- title:
--   Energy estimate for the trace of a homogeneous TSP solution (eqs. (3.5)-(3.18))
-- statement:
--   Let $(u_+,u_-)$ solve the homogeneous TSP ($g_1=g_2=0$) under (2.2), with growth only at infinity, and let $w(s)=u_-(s,f(s))$ be the trace on $\Gamma$. Then $w$ is bounded and continuous, and there are $C_0\ge0$ and $R(A)\to0$ as $A\to\infty$ such that for all $A>0$
--   $$\int_{-A}^A|w|^2\le C_0\Big(\int_{-A}^A(W_\infty-W_A)W_A+\int_{\mathbb R\setminus[-A,A]}W_A^2+R(A)\Big),\qquad W_A(s)=\int_{-A}^A(1+|s-t|)^{-3/2}|w(t)|\,dt .$$
--   *Proof (paper).* Use Green's identities (3.5)-(3.13) in $D^\pm_{h_\pm}(A)$ with the multipliers $\theta=1$ and $\varphi(t)=2(t-h'_\pm)$ chosen by the sign of $(\mu-1)$ and $k_+^2-k_-^2\mu$, which gives (3.14). Compare with the truncated radiating fields (3.15) and use Lemma 3.1 to get (3.16), then (3.18) since $-n_2\ge\epsilon>0$. The remainder is $R=R_-(A)+R_+(A)$, which tends to 0 by [42, Theorem 3.1, Steps 5-7] and Lemma 2.7.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 3, proof of Theorem 3.3, equations (3.5)-(3.18) with Lemma 3.1 ([24, Lemma 5.2]), Lemma 2.7 and [42, Thm 3.1, Steps 5-7].

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

/-- Proof of Theorem 3.3, eqs. (3.5)-(3.18): for a solution of the homogeneous TSP, the trace
`w(s) = u₋(s, f(s))` is bounded and continuous and satisfies, for all `A > 0`,
`∫_{-A}^{A} |w|² ≤ C₀ (∫_{-A}^{A} (W_∞ - W_A) W_A + ∫_{ℝ∖[-A,A]} W_A² + R(A))` with
`W_A(s) = ∫_{-A}^{A} (1+|s-t|)^{-3/2} |w(t)| dt` and a remainder `R(A) → 0`. -/
theorem tsp_trace_energy (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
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
    Continuous (fun s => wm (gpt f s)) ∧ (∃ M, ∀ s, ‖wm (gpt f s)‖ ≤ M) ∧
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∃ R : ℝ → ℝ, Tendsto R atTop (𝓝 0) ∧ ∀ A : ℝ, 0 < A →
      ∫ t in Set.Icc (-A) A, ‖wm (gpt f t)‖ ^ 2 ≤
        C0 * ((∫ s in Set.Icc (-A) A,
            ((∫ t, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖wm (gpt f t)‖) -
              ∫ t in Set.Icc (-A) A, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖wm (gpt f t)‖) *
            ∫ t in Set.Icc (-A) A, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖wm (gpt f t)‖) +
          (∫ s in (Set.Icc (-A) A)ᶜ,
            (∫ t in Set.Icc (-A) A, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖wm (gpt f t)‖) ^ 2) +
          R A) := by
  sorry

end RoughSurfaceScattering
