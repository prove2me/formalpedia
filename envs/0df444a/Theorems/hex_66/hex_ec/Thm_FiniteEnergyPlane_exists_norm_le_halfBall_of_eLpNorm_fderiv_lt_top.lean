-- Prove2me | Theorems.hex_66.hex_ec.Thm_FiniteEnergyPlane_exists_norm_le_halfBall_of_eLpNorm_fderiv_lt_top
-- name    : FiniteEnergyPlane.exists_norm_le_halfBall_of_eLpNorm_fderiv_lt_top
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-30T15:47:05.609338+00:00
-- url     : https://prove2.me/theorems/66ecdb8b-66c0-5a8a-a472-2e5885a69041
-- title:
--   A C^1 function on an open half-ball with f and Df in L^p, p > 2, is bounded
-- statement:
--   Let $p>2$, let $F$ be a real Banach space, $c\in\mathbb C$, $r>0$, and
--   $$V=\{z\in\mathbb C:\ |z-c|<r,\ \operatorname{Im}z>0\}.$$
--   If $f:\mathbb C\to F$ is of class $C^1$ on $V$ and both $f$ and $Df$ lie in $L^p(V)$, then $f$ is bounded on $V$: there is $M$ with $\|f(z)\|\le M$ for all $z\in V$.
--
--   No regularity or boundary values of $f$ on $\partial V$ are assumed.
--
--   Role: a sup bound for $W^{1,p}$ functions on half-balls touching the real axis, for use in boundary regularity of pseudoholomorphic half-disks where the functions are only known to be smooth in the open half-ball (compare `FiniteEnergyPlane.exists_norm_le_halfDisk_of_eLpNorm_fderiv_le`, which assumes $C^1$ up to the axis).
--
--   **Formalization Note** $V$ is `ball c r ∩ {z | 0 < z.im}`; $C^1$ on $V$ is `ContDiffOn ℝ 1 f V`; $Df$ is `fderiv ℝ f`; membership in $L^p(V)$ is `eLpNorm … (ENNReal.ofReal p) (volume.restrict V) < ⊤`.
-- source:
--   D. Gilbarg and N. S. Trudinger, Elliptic Partial Differential Equations of Second Order, § 7.8

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

namespace FiniteEnergyPlane

open MeasureTheory Metric

/-- Boundedness on an open half-ball from `W^{1,p}` bounds, `p > 2`. Let `F` be a real Banach
space, `c ∈ ℂ`, `r > 0`, and `V = {z : |z - c| < r, Im z > 0}`. If `f : ℂ → F` is `C¹` on `V`
and both `f` and its derivative `Df` lie in `L^p(V)`, then `f` is bounded on `V`. Nothing is
assumed about `f` on the boundary of `V`. -/
theorem exists_norm_le_halfBall_of_eLpNorm_fderiv_lt_top {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (p : ℝ) (hp : 2 < p) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (f : ℂ → F) (hf : ContDiffOn ℝ 1 f (ball c r ∩ {z : ℂ | 0 < z.im}))
    (hfp : eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball c r ∩ {z : ℂ | 0 < z.im})) < ⊤)
    (hdf : eLpNorm (fderiv ℝ f) (ENNReal.ofReal p)
      (volume.restrict (ball c r ∩ {z : ℂ | 0 < z.im})) < ⊤) :
    ∃ M : ℝ, ∀ z ∈ ball c r ∩ {z : ℂ | 0 < z.im}, ‖f z‖ ≤ M := by
  sorry

end FiniteEnergyPlane
