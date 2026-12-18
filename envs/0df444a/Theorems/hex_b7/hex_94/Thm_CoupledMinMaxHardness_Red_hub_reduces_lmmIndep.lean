-- Prove2me | Theorems.hex_b7.hex_94.Thm_CoupledMinMaxHardness_Red_hub_reduces_lmmIndep
-- name    : CoupledMinMaxHardness.Red.hub_reduces_lmmIndep
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:34:05.673817+00:00
-- url     : https://prove2.me/theorems/b794ea44-e884-5cb5-85cc-f17a7c3ca858
-- title:
--   The LinVI hub reduces to LR-LocalMinMax-Indep with a bilinear objective
-- statement:
--   The LinVI hub reduces in polynomial time to LR-LocalMinMax-Indep (Problem 5) restricted to the instances with
--
--   $$
--   \epsilon = 10^{-6},\quad \delta = 10^{-3},\quad L\le 1,\quad G\le 6\sqrt d,\quad \sup_{[0,1]^{2d}}\|\nabla f\|_\infty\le 2,
--   $$
--
--   a bilinear objective and linear constraints.
--
--   The reduction uses the objective $f(x,y)=x^\top(Dy+c)$, an unconstrained minimizing player, and the imitation constraint $|y_j-x_j|\le 0$ for the maximizing player, relaxed by $\nu = 10^{-6}/d$. Every rational local min-max solution $(x,y)$ gives an answer $x$ of the hub instance, and an exact solution of the affine VI gives a solution of the local min-max instance, so the answer $\bot$ never applies.
--
--   **Formalization Note** Search problems, reductions and PPAD are the published `TetrisHard.Rows.SearchProblem`, `CardinalMatching.SearchReduces` and `QuasiStrictNE.PPAD`; `linVIHub` is the published hub problem (LinVI at accuracy $1/288$ against single-coordinate deviations with $\|D\|_1,\|D\|_\infty\le 1$, $d\ge1$).
-- source:
--   Bernasconi, Castiglioni, Celli, Farina, Improved Hardness Results for Min-Max Optimization with Coupled Constraints, arXiv:2411.03248v3, Theorem 3.2 and its proof, Section E.2, pp. 49-51; Lemma E.2

import Mathlib
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_88.hex_b4.Def_CoupledMinMaxHardness_Complexity
import Definitions.hex_62.hex_00.Def_CoupledMinMaxHardness_Problems
import Definitions.hex_8f.hex_d2.Def_CoupledMinMaxHardness_Hub

set_option autoImplicit false

open scoped Matrix

namespace CoupledMinMaxHardness.Red

/-- The LinVI hub reduces to LR-LocalMinMax-Indep with `ϵ = 10⁻⁶`, `δ = 10⁻³`, `L ≤ 1`,
`G ≤ 6√d`, `∥∇f∥∞ ≤ 2`, the bilinear objective `f(x, y) = xᵀ(Dy + c)` and linear constraints. -/
theorem hub_reduces_lmmIndep :
    CardinalMatching.SearchReduces linVIHub
      (lrLocalMinMaxIndep fun I =>
        I.ε = 1 / 1000000 ∧ I.δ = 1 / 1000 ∧ (I.L : ℝ) ≤ 1 ∧
        (I.G : ℝ) ≤ 6 * Real.sqrt I.d ∧ I.toFun.GradInfBound 2 ∧ I.toFun.Bilinear ∧
        I.toMMCore.LinearConstraints) := by sorry

end CoupledMinMaxHardness.Red
