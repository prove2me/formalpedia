-- Prove2me | Theorems.hex_50.hex_b1.Thm_CoupledMinMaxHardness_Red_hub_reduces_gdaJC
-- name    : CoupledMinMaxHardness.Red.hub_reduces_gdaJC
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:34:59.105898+00:00
-- url     : https://prove2.me/theorems/50b13a04-8d49-5e39-a310-d50dc13de24a
-- title:
--   The LinVI hub reduces to GDAFixedPoint-JC with a quadratic-linear objective
-- statement:
--   The LinVI hub reduces in polynomial time to GDAFixedPoint-JC (Problem 6) restricted to the instances with
--
--   $$
--   \alpha = \frac{\rho_*^2}{3600} = \frac{1}{298598400},\quad L\le 7,\quad G\le 10\sqrt d,\quad \sup_{[0,1]^{2d}}\|\nabla f\|_\infty\le 3,
--   $$
--
--   where $\rho_*=1/288$, and an objective that is quadratic in $x$ and linear in $y$.
--
--   The instance is the one of Section E.1 ($f(x,y)=(x-y)^\top(Dx+c)$, $\|x-y\|_\infty\le\rho_*/4$). By Lemma 3.5 an $\alpha$-approximate GDA fixed point satisfies the single-coordinate local min-max conditions with $\epsilon=4\alpha+\tfrac72\delta^2=\rho_*^2/60$ at $\delta=\rho_*/15$, which gives an answer of the hub instance.
--
--   **Formalization Note** Search problems, reductions and PPAD are the published `TetrisHard.Rows.SearchProblem`, `CardinalMatching.SearchReduces` and `QuasiStrictNE.PPAD`; `linVIHub` is the published hub problem (LinVI at accuracy $1/288$ against single-coordinate deviations with $\|D\|_1,\|D\|_\infty\le 1$, $d\ge1$).
-- source:
--   Bernasconi, Castiglioni, Celli, Farina, Improved Hardness Results for Min-Max Optimization with Coupled Constraints, arXiv:2411.03248v3, Theorem 3.1 and its proof, Section E.1, pp. 46-49; Lemma 3.5

import Mathlib
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_88.hex_b4.Def_CoupledMinMaxHardness_Complexity
import Definitions.hex_62.hex_00.Def_CoupledMinMaxHardness_Problems
import Definitions.hex_8f.hex_d2.Def_CoupledMinMaxHardness_Hub

set_option autoImplicit false

open scoped Matrix

namespace CoupledMinMaxHardness.Red

/-- The LinVI hub reduces to GDAFixedPoint-JC with `α = ρ∗²/3600 = 1/298598400`, `L ≤ 7`,
`G ≤ 10√d`, `∥∇f∥∞ ≤ 3` and the quadratic-linear objective `f(x, y) = (x − y)ᵀ(Dx + c)`
(Section E.1 with Lemma 3.5). -/
theorem hub_reduces_gdaJC :
    CardinalMatching.SearchReduces linVIHub
      (gdaFixedPointJC fun I =>
        I.α = 1 / 298598400 ∧ (I.L : ℝ) ≤ 7 ∧ (I.G : ℝ) ≤ 10 * Real.sqrt I.d ∧
        I.toFun.GradInfBound 3 ∧ I.toFun.QuadLin) := by sorry

end CoupledMinMaxHardness.Red
