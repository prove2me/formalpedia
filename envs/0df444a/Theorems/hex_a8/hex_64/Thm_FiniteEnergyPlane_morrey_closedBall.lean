-- Prove2me | Theorems.hex_a8.hex_64.Thm_FiniteEnergyPlane_morrey_closedBall
-- name    : FiniteEnergyPlane.morrey_closedBall
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-29T20:04:09.999834+00:00
-- url     : https://prove2.me/theorems/a86467cc-6822-5362-ba21-16aeb947f706
-- title:
--   Morrey's inequality on the closed unit disk for exponents p greater than two
-- statement:
--   Let $D\subset\mathbb{C}$ be the closed unit disk and $p>2$; $L^p$ norms are taken over the open disk. There is a constant $C$ such that every $C^1$ function $u:D\to\mathbb{C}$ satisfies, for all $x,y\in D$,
--   $$|u(x)-u(y)|\le C\big(\|u\|_{L^p}+\|Du\|_{L^p}\big)\,|x-y|^{1-2/p}\qquad\text{and}\qquad |u(x)|\le C\big(\|u\|_{L^p}+\|Du\|_{L^p}\big).$$
--
--   Role: uniform Hölder and sup bounds up to the boundary for functions on the disk with $L^p$-bounded derivatives, used for compactness of approximate solutions of boundary value problems on the disk.
--
--   **Formalization Note** $D$ is `closedBall 0 1`, $L^p$ norms are `eLpNorm` with exponent `ENNReal.ofReal p` and Lebesgue measure restricted to the open ball `ball 0 1`, and $Du$ is `fderiv ℝ u`. $C^1$ on $D$ is `ContDiffOn ℝ 1 u (closedBall 0 1)`. Both inequalities are stated in `ℝ≥0∞` (`ENNReal.ofReal` of the left side), so no finiteness hypotheses on the norms are needed.
-- source:
--   D. Gilbarg, N. S. Trudinger, Elliptic Partial Differential Equations of Second Order, Springer (2001), Theorem 7.17 and Section 7.8 (Morrey's inequality on a Lipschitz domain)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Morrey's inequality on the closed unit disk `D`, `p > 2`: there is a constant `C` such that every
`C¹` function `u` on `D` satisfies, for all `x, y ∈ D`,
`|u x - u y| ≤ C (‖u‖_{L^p} + ‖Du‖_{L^p}) |x - y|^{1 - 2/p}` and `|u x| ≤ C (‖u‖_{L^p} + ‖Du‖_{L^p})`
(norms on the open disk). -/
theorem morrey_closedBall (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ u : ℂ → ℂ, ContDiffOn ℝ 1 u (closedBall 0 1) →
      ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
        ENNReal.ofReal ‖u x - u y‖ ≤
            C * (eLpNorm u (ENNReal.ofReal p) (volume.restrict (ball 0 1)) +
              eLpNorm (fun z => fderiv ℝ u z) (ENNReal.ofReal p) (volume.restrict (ball 0 1))) *
              ENNReal.ofReal (dist x y ^ (1 - 2 / p)) ∧
          ENNReal.ofReal ‖u x‖ ≤
            C * (eLpNorm u (ENNReal.ofReal p) (volume.restrict (ball 0 1)) +
              eLpNorm (fun z => fderiv ℝ u z) (ENNReal.ofReal p) (volume.restrict (ball 0 1))) := by
  sorry

end FiniteEnergyPlane
