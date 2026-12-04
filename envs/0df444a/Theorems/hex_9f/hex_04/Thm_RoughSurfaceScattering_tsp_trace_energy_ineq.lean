-- Prove2me | Theorems.hex_9f.hex_04.Thm_RoughSurfaceScattering_tsp_trace_energy_ineq
-- name    : RoughSurfaceScattering.tsp_trace_energy_ineq
-- status  : Open
-- author  : @もち
-- created : 2026-12-04T00:44:08.359412+00:00
-- url     : https://prove2.me/theorems/9f044faa-7ff2-58a1-9111-b5544495ee0d
-- title:
--   Truncated energy inequality for the trace of a homogeneous TSP solution
-- statement:
--   Under the hypotheses of `tsp_trace_energy` (a solution $(w_+,w_-)$ of the homogeneous transmission problem with $BC^1$ strips, growth bound, UPRC/DPRC), let $w(t)=w_-(t,f(t))$ and $W_A(s)=\int_{-A}^{A}(1+|s-t|)^{-3/2}|w(t)|\,dt$. There are $C_0\ge0$ and $R(A)\to0$ such that for all $A>0$
--   $$\int_{-A}^A|w|^2\le C_0\Big(\int_{-A}^A(W_\infty-W_A)W_A+\int_{\mathbb R\setminus[-A,A]}W_A^2+R(A)\Big).$$
--   *Proof sketch.* This follows eqs. (3.5)–(3.18) of the paper.
--   1. Apply Green's theorem to $w_\pm$ on the truncated domains $\{|x_1|<A\}$ between $\Gamma_{h_-}$ and $\Gamma_{h_+}$, using the transmission conditions on $\Gamma$.
--   2. The imaginary part of the resulting identity, together with the UPRC/DPRC representations on $\Gamma_{h_\pm}$, controls $\int|w|^2$ (using $\mu$, $k_\pm$ and the parameter condition).
--   3. The side contributions at $x_1=\pm A$ go into $R(A)$, which tends to $0$ by the growth bound and the $BC^1$ bounds.
--   4. The cross terms are estimated using the kernel bound $(1+|s-t|)^{-3/2}$ for the Dirichlet-to-Neumann-type operators.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, proof of Theorem 3.3, eqs. (3.5)-(3.18) (energy identity on truncated domains, Rellich-type estimate and the kernel bound (1+|s-t|)^{-3/2} following Chandler-Wilde & Zhang / Chandler-Wilde & Monk 2005).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem tsp_trace_energy_ineq (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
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
