-- Prove2me | Theorems.hex_a7.hex_db.Thm_BOLDSelect_Balance_bold_gamma_ratio_bounded_of_consistent
-- name    : BOLDSelect.Balance.bold_gamma_ratio_bounded_of_consistent
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T23:46:05.405948+00:00
-- url     : https://prove2.me/theorems/a7db2778-783d-5ea8-be77-964fe68f6ba7
-- title:
--   Along a consistent run, $\Gamma_{x^*,y}/\Gamma_{x^*,z}$ stays bounded
-- statement:
--   Work in the setting of Theorem 1 of the paper, along a single path satisfying the strong law. Let $x^*$ be the alternative with the largest true mean. Let $x^0,x^1,\dots$ be a consistent run of BOLD, i.e. $N^n_x\to\infty$ for every $x$. Then for any two suboptimal alternatives $y,z\ne x^*$,
--
--   $$\limsup_{n\to\infty}\frac{\Gamma^n_{x^*,y}}{\Gamma^n_{x^*,z}}<\infty ,$$
--
--   where $\Gamma^n_{x^*,y}=N^n_{x^*}I_{x^*}(u^n_{x^*,y};\theta^n_{x^*})+N^n_yI_y(u^n_{x^*,y};\theta^n_y)$ is the quantity (11) minimised in (13). This is a first step toward Theorem 4, the individual balance conditions $\Gamma^n_{x^*,y}/\Gamma^n_{x^*,z}\to1$: all the $\Gamma$'s grow at the same linear rate. It follows from Theorem 2 together with $\Gamma^n_{x^*,y}\asymp\min\{N^n_{x^*},N^n_y\}$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4 p. 3374, Theorem 4 (first step: boundedness of the ratios), using Theorem 2

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace BOLDSelect.Balance

theorem bold_gamma_ratio_bounded_of_consistent
    {M : ℕ} (hM : 2 < M)
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (w : Fin M → ℕ → ℝ) (hwΘ : ∀ x k, w x k ∈ Θ x)
    (hLLN : ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, w x j) / (k : ℝ)) atTop
      (𝓝 (μ x)))
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (xs : ℕ → Fin M)
    (hxs : IsBOLD Fam θ0 w xs)
    (hcons : ∀ x : Fin M, Tendsto (fun n => sampleCount xs n x) atTop atTop) :
    ∀ y z : Fin M, y ≠ xstar → z ≠ xstar →
      limsup (fun n => gammaRate Fam (sampleCount xs n) (sampleMean θ0 w xs n) xstar y /
        gammaRate Fam (sampleCount xs n) (sampleMean θ0 w xs n) xstar z) atTop < ⊤ := by sorry

end BOLDSelect.Balance
