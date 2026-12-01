-- Prove2me | Theorems.hex_80.hex_12.Thm_BOLDSelect_Balance_gammaRate_tendsto_top
-- name    : BOLDSelect.Balance.gammaRate_tendsto_top
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:13:55.066484+00:00
-- url     : https://prove2.me/theorems/80129a9d-7a3d-5729-b208-37dd2bae70c4
-- title:
--   $\Gamma^n_{x,y}\to\infty$ when both alternatives are sampled infinitely often
-- statement:
--   Let $x \ne y$ be two alternatives, and let $H_x=[a_x,b_x]$, $H_y=[a_y,b_y]$ be the intervals of Assumption 1. Along a sequence of states $n=0,1,\dots$, let $N^n_x, N^n_y$ be sample sizes and $\theta^n_x,\theta^n_y$ sample means, and let
--
--   $$\Gamma^n_{x,y}=N^n_x\,I_x\big(u^n_{x,y};\theta^n_x\big)+N^n_y\,I_y\big(u^n_{x,y};\theta^n_y\big)\in[0,\infty]$$
--
--   be the rescaled approximate rate (11). Suppose that Assumption 1 holds, and that
--
--   1. $N^n_x\to\infty$ and $N^n_y\to\infty$;
--   2. $\theta^n_x\to\mu_x$ and $\theta^n_y\to\mu_y$, where $\mu_x\ne\mu_y$, $\mu_x$ lies in the interior of $H_x$ and $\mu_y$ in the interior of $H_y$.
--
--   Then
--
--   $$\lim_{n\to\infty}\Gamma^n_{x,y}=\infty.$$
--
--   This is the first half of the key step in the consistency proof of BOLD (Theorem 1): when the leader $x^{*,n}$ and an alternative $x$ are both sampled infinitely often, $\Gamma^n_{x^{*,n},x}$ grows without bound. An alternative that is sampled only finitely often has bounded $\Gamma$, so it is eventually selected by the minimisation (13).
--
--   **Formalization Note** The conclusion holds for any point $u^n_{x,y}$ in (11), not only for a solution of (10); in particular it covers the junk value of `root` when (10) has no solution. Sample sizes and means are arbitrary sequences `N`, `θ` here, so the lemma applies directly to `sampleCount` and `sampleMean` along a BOLD run.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4 p. 3374, discussion after Theorem 1 ("we show that Γ^n_{x*,n,x} increases over time when both x*,n and x are sampled infinitely often"), with Γ from (11) p. 3372 and Assumption 1 p. 3373

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory Filter Topology
open scoped ENNReal

namespace BOLDSelect.Balance

/-- Discussion after Theorem 1 (p. 3374): if two alternatives `x, y` are both sampled infinitely
often and their sample means converge to distinct limits `μx, μy` in the interiors of `H_x, H_y`,
then under Assumption 1 the rescaled rate `Γ_{x,y}` of (11) tends to `∞`. This holds for every
choice of the point `u_{x,y}` in (11) (in particular for the junk value of `root`). -/
theorem gammaRate_tendsto_top {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (a b : Fin M → ℝ)
    (hA1 : Assumption1 Fam a b) (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (x y : Fin M)
    (μx μy : ℝ) (hne : μx ≠ μy) (hμx : μx ∈ Set.Ioo (a x) (b x))
    (hμy : μy ∈ Set.Ioo (a y) (b y))
    (hNx : Tendsto (fun n => N n x) atTop atTop) (hNy : Tendsto (fun n => N n y) atTop atTop)
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 μx)) (hθy : Tendsto (fun n => θ n y) atTop (𝓝 μy)) :
    Tendsto (fun n => gammaRate Fam (N n) (θ n) x y) atTop (𝓝 ⊤) := by sorry

end BOLDSelect.Balance
