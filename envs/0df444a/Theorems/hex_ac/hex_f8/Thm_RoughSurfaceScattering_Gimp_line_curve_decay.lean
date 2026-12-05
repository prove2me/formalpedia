-- Prove2me | Theorems.hex_ac.hex_f8.Thm_RoughSurfaceScattering_Gimp_line_curve_decay
-- name    : RoughSurfaceScattering.Gimp_line_curve_decay
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T04:46:22.70291+00:00
-- url     : https://prove2.me/theorems/acf8aee5-eb44-59fe-9f08-e500a618471f
-- title:
--   Uniform decay of the impedance Green's function between a horizontal line above Gamma and Gamma
-- statement:
--   Let $f\in BC^{1,1}$, $k>0$, $a<\inf f$ and $h>\sup f$, and let $G(x,y)=G_k^{+(I)}(x,y;a)$. Write $\gamma(s)=(s,f(s))$ and let $n'$ be the upward unit normal. Then:
--   - $(s,t)\mapsto G((t,h),\gamma(s))$ and $(s,t)\mapsto\partial_{n'(\gamma(s))}G((t,h),\gamma(s))$ are continuous on $\mathbb R^2$;
--   - there is $C$ such that for all $s,t$,
--   $$|G((t,h),\gamma(s))|+\big|\partial_{n'(\gamma(s))}G((t,h),\gamma(s))\big|\le C(1+|t-s|)^{-3/2}.$$
--
--   *Proof sketch.*
--   1. Since $\gamma(s)_2\le\sup f<h$, we have $|(t,h)-\gamma(s)|\ge h-\sup f>0$. Also $a<\gamma(s)_2$, so we are off the diagonal and inside the half-plane, where $G$ is smooth (`Gimp_contDiffAt_offdiag`). Continuity follows.
--   2. Chandler-Wilde's bound gives
--   $$|G(x,y)|,\ |\nabla_yG(x,y)|\le C(1+x_2-a)(1+y_2-a)\,|x-y|^{-3/2}$$
--   for $|x-y|\ge\epsilon$. Here $x_2=h$ and $y_2\in[\inf f,\sup f]$ are bounded, and $|n'|=1$.
--   3. Since $|x-y|\ge\max(\epsilon,|t-s|)$, we get $|x-y|^{-3/2}\lesssim(1+|t-s|)^{-3/2}$.
-- source:
--   S. N. Chandler-Wilde, Impedance problem for scattering by an infinite rough surface, Math. Methods Appl. Sci. 20 (1997), Lemma 2.2 / Thm. 2.1 (bounds $|G(x,y)|,|\nabla_yG(x,y)|\le C(1+x_2-a)(1+y_2-a)|x-y|^{-3/2}$ for $|x-y|\ge\epsilon$); C. Wu and J. Yang, arXiv:2406.06129v2, Lemma 2.1.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem Gimp_line_curve_decay (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (a : ℝ) (ha : a < finf f) (h : ℝ) (hh : fsup f < h) :
    Continuous (fun p : ℝ × ℝ => Gimp k a 1 (pt p.2 h) (gpt f p.1)) ∧
    Continuous (fun p : ℝ × ℝ =>
      fderiv ℝ (fun y => Gimp k a 1 (pt p.2 h) y) (gpt f p.1) (normalUp f p.1)) ∧
    ∃ C : ℝ, ∀ t s : ℝ,
      ‖Gimp k a 1 (pt t h) (gpt f s)‖ ≤ C * (1 + |t - s|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun y => Gimp k a 1 (pt t h) y) (gpt f s) (normalUp f s)‖ ≤
        C * (1 + |t - s|) ^ (-(3 / 2 : ℝ)) := by
  sorry

end RoughSurfaceScattering
