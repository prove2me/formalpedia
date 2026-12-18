-- Prove2me | Theorems.hex_b0.hex_3b.Thm_CoupledMinMaxHardness_Red_hub_reduces_gdaIndep
-- name    : CoupledMinMaxHardness.Red.hub_reduces_gdaIndep
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:34:22.467775+00:00
-- url     : https://prove2.me/theorems/b03b1482-9a18-5f31-b064-6f9d3e616ed4
-- title:
--   The LinVI hub reduces to GDAFixedPoint-Indep with a bilinear objective
-- statement:
--   The LinVI hub reduces in polynomial time to GDAFixedPoint-Indep (Problem 7) restricted to the instances with
--
--   $$
--   \alpha = \tfrac{1}{2000},\quad L\le 1,\quad G\le 6\sqrt d,\quad \sup_{[0,1]^{2d}}\|\nabla f\|_\infty\le 2,
--   $$
--
--   a bilinear objective and linear constraints.
--
--   The reduction uses $f(x,y)=x^\top(Dy+c)$, an unconstrained minimizing player and the imitation constraint $|y_j-x_j|\le 0$ for the maximizing player, relaxed by $\nu = 1/(2000d)$. An $\alpha$-approximate fixed point $(x,y)$ of the separately projected GDA map gives an answer $x$ of the hub instance.
--
--   **Formalization Note** Search problems, reductions and PPAD are the published `TetrisHard.Rows.SearchProblem`, `CardinalMatching.SearchReduces` and `QuasiStrictNE.PPAD`; `linVIHub` is the published hub problem (LinVI at accuracy $1/288$ against single-coordinate deviations with $\|D\|_1,\|D\|_\infty\le 1$, $d\ge1$).
-- source:
--   Bernasconi, Castiglioni, Celli, Farina, Improved Hardness Results for Min-Max Optimization with Coupled Constraints, arXiv:2411.03248v3, Theorem 3.2 and its proof, Section E.2, pp. 49-51; Lemma 3.5

import Mathlib
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_88.hex_b4.Def_CoupledMinMaxHardness_Complexity
import Definitions.hex_62.hex_00.Def_CoupledMinMaxHardness_Problems
import Definitions.hex_8f.hex_d2.Def_CoupledMinMaxHardness_Hub

set_option autoImplicit false

open scoped Matrix

namespace CoupledMinMaxHardness.Red

/-- The LinVI hub reduces to GDAFixedPoint-Indep with `α = 1/2000`, `L ≤ 1`, `G ≤ 6√d`,
`∥∇f∥∞ ≤ 2`, the bilinear objective `f(x, y) = xᵀ(Dy + c)` and linear constraints. -/
theorem hub_reduces_gdaIndep :
    CardinalMatching.SearchReduces linVIHub
      (gdaFixedPointIndep fun I =>
        I.α = 1 / 2000 ∧ (I.L : ℝ) ≤ 1 ∧ (I.G : ℝ) ≤ 6 * Real.sqrt I.d ∧
        I.toFun.GradInfBound 2 ∧ I.toFun.Bilinear ∧ I.toMMCore.LinearConstraints) := by sorry

end CoupledMinMaxHardness.Red
