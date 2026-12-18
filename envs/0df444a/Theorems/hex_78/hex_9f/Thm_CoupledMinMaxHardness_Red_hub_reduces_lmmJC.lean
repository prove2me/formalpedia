-- Prove2me | Theorems.hex_78.hex_9f.Thm_CoupledMinMaxHardness_Red_hub_reduces_lmmJC
-- name    : CoupledMinMaxHardness.Red.hub_reduces_lmmJC
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:34:05.836185+00:00
-- url     : https://prove2.me/theorems/789f2967-18af-59e0-bb01-26633503bf51
-- title:
--   The LinVI hub reduces to LR-LocalMinMax-JC with a quadratic-linear objective
-- statement:
--   The LinVI hub reduces in polynomial time to LR-LocalMinMax-JC (Problem 4) restricted to the instances with
--
--   $$
--   \epsilon = \frac{\rho_*^2}{60} = \frac{1}{4976640},\quad \delta = \frac{\rho_*}{15}=\frac{1}{4320},\quad L\le 7,\quad G\le 10\sqrt d,\quad \sup_{[0,1]^{2d}}\|\nabla f\|_\infty\le 3,
--   $$
--
--   where $\rho_*=1/288$, and an objective that is quadratic in $x$ and linear in $y$.
--
--   The reduction uses $f(x,y) = (x-y)^\top(Dx+c)$ and the jointly convex constraint $\|x-y\|_\infty\le\Delta$ with $\Delta=\rho_*/4$. Combining single-coordinate deviations of the two players, every local min-max solution $(x,y)$ gives an answer $x$ of the hub instance; an exact solution of the affine VI gives a solution, so $\bot$ never applies.
--
--   **Formalization Note** Search problems, reductions and PPAD are the published `TetrisHard.Rows.SearchProblem`, `CardinalMatching.SearchReduces` and `QuasiStrictNE.PPAD`; `linVIHub` is the published hub problem (LinVI at accuracy $1/288$ against single-coordinate deviations with $\|D\|_1,\|D\|_\infty\le 1$, $d\ge1$).
-- source:
--   Bernasconi, Castiglioni, Celli, Farina, Improved Hardness Results for Min-Max Optimization with Coupled Constraints, arXiv:2411.03248v3, Theorem 3.1 and its proof, Section E.1, pp. 46-49; Lemma E.1

import Mathlib
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_88.hex_b4.Def_CoupledMinMaxHardness_Complexity
import Definitions.hex_62.hex_00.Def_CoupledMinMaxHardness_Problems
import Definitions.hex_8f.hex_d2.Def_CoupledMinMaxHardness_Hub

set_option autoImplicit false

open scoped Matrix

namespace CoupledMinMaxHardness.Red

/-- The LinVI hub reduces to LR-LocalMinMax-JC with `ϵ = ρ∗²/60 = 1/4976640`,
`δ = ρ∗/15 = 1/4320`, `L ≤ 7`, `G ≤ 10√d`, `∥∇f∥∞ ≤ 3` and the quadratic-linear objective
`f(x, y) = (x − y)ᵀ(Dx + c)` (Section E.1, pp. 46-49, with `Δ = ρ∗/4`). -/
theorem hub_reduces_lmmJC :
    CardinalMatching.SearchReduces linVIHub
      (lrLocalMinMaxJC fun I =>
        I.ε = 1 / 4976640 ∧ I.δ = 1 / 4320 ∧ (I.L : ℝ) ≤ 7 ∧
        (I.G : ℝ) ≤ 10 * Real.sqrt I.d ∧ I.toFun.GradInfBound 3 ∧ I.toFun.QuadLin) := by sorry

end CoupledMinMaxHardness.Red
