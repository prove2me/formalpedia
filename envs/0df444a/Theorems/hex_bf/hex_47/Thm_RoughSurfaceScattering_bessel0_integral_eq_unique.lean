-- Prove2me | Theorems.hex_bf.hex_47.Thm_RoughSurfaceScattering_bessel0_integral_eq_unique
-- name    : RoughSurfaceScattering.bessel0_integral_eq_unique
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T05:58:02.637533+00:00
-- url     : https://prove2.me/theorems/bf47c56f-ae5c-54b4-b4f2-31cb933ec4d1
-- title:
--   Uniqueness for the integrated Bessel equation of order zero with zero initial value
-- statement:
--   Let $R>0$ and $k\in\mathbb R$. Let $f:[0,R]\to\mathbb C$ be continuous with $f(0)=0$. Suppose that for every $s\in(0,R)$, $f$ is differentiable at $s$ with
--   $$s\,f'(s)=-k^2\int_0^s t\,f(t)\,dt .$$
--   Then $f\equiv0$ on $[0,R]$.
--
--   *Proof sketch.*
--   1. From the equation, $|f'(s)|\le\frac{k^2}{s}\int_0^s t\,|f(t)|\,dt\le k^2\int_0^s|f(t)|\,dt$ for $0<s<R$, since $t/s\le1$.
--   2. Integrate, using $f(0)=0$ and continuity at the endpoints: $|f(s)|\le k^2R\int_0^s|f|$.
--   3. Gronwall's inequality with zero initial value gives $f\equiv0$.
--
--   Equivalently: the only solution of Bessel's equation of order $0$ that is bounded at $0$ and vanishes there is zero.
-- source:
--   G. N. Watson, A Treatise on the Theory of Bessel Functions, Sec. 3.5 (regular solutions at the origin); E. A. Coddington and N. Levinson, Theory of Ordinary Differential Equations, Ch. 4 (regular singular points); Gronwall's inequality.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology Set

namespace RoughSurfaceScattering

theorem bessel0_integral_eq_unique (k R : ℝ) (hR : 0 < R) (f : ℝ → ℂ)
    (hc : ContinuousOn f (Icc 0 R))
    (hd : ∀ s ∈ Ioo 0 R, ∃ d : ℂ, HasDerivAt f d s ∧
      (s : ℂ) * d = -((k : ℂ) ^ 2) * ∫ t in (0 : ℝ)..s, (t : ℂ) * f t)
    (h0 : f 0 = 0) : ∀ s ∈ Icc 0 R, f s = 0 := by
  sorry

end RoughSurfaceScattering
