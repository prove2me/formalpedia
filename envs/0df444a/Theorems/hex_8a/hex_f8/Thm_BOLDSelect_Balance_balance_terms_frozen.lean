-- Prove2me | Theorems.hex_8a.hex_f8.Thm_BOLDSelect_Balance_balance_terms_frozen
-- name    : BOLDSelect.Balance.balance_terms_frozen
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:58:48.037441+00:00
-- url     : https://prove2.me/theorems/8af875b1-f72f-5dcd-b124-04efce00ffa9
-- title:
--   Balance terms against an alternative sampled finitely often
-- statement:
--   Work under the parameter-space convention and Assumptions 1–3 of the paper. Let $(N^n,\theta^n)$ be a sequence of states (sample sizes and plug-in means) and let $z,y$ be alternatives with $\mu_y\in(a_y,b_y)$. Suppose that:
--
--   1. eventually $N^n_z=K$ and $\theta^n_z=p$ for some $p\in\Theta_z$ with $p\neq\mu_y$, so that $z$ is no longer sampled and its mean is frozen;
--   2. $\theta^n_y\in\Theta_y$ for all $n$, $N^n_y\to\infty$, and $\theta^n_y\to\mu_y$.
--
--   Let $u^n_{z,y}$ and $u^n_{y,z}$ be the solutions of (10) selected by the algorithm. Then, in $[0,\infty]$,
--
--   $$\frac{I_z(u^n_{z,y};\theta^n_z)}{I_y(u^n_{z,y};\theta^n_y)}\longrightarrow\infty, \qquad \frac{I_y(u^n_{y,z};\theta^n_y)}{I_z(u^n_{y,z};\theta^n_z)}\longrightarrow0 .$$
--
--   These are the two limits of the individual terms of the balance sum in (12) used in the proof of Theorem 1 (§4). If the frozen alternative $z$ is the current best, its term against $y$ blows up, so (12) holds and BOLD samples $z$. If $y$ is the current best, its term against $z$ vanishes.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3 p. 3372 eqs. (10) and (12); §4 pp. 3373-3374, Assumptions 1-3 and the proof of Theorem 1

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem balance_terms_frozen {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (z y : Fin M) (hμy : μ y ∈ Ioo (a y) (b y))
    (p : ℝ) (hp : p ∈ Θ z) (hne : p ≠ μ y) (K : ℕ)
    (hNz : ∀ᶠ n in atTop, N n z = K) (hθz : ∀ᶠ n in atTop, θ n z = p)
    (hθy : ∀ n, θ n y ∈ Θ y) (hNy : Tendsto (fun n => N n y) atTop atTop)
    (hθyl : Tendsto (fun n => θ n y) atTop (𝓝 (μ y))) :
    Tendsto (fun n => rateE Fam z (root Fam (N n) (θ n) z y) (θ n z) /
        rateE Fam y (root Fam (N n) (θ n) z y) (θ n y)) atTop (𝓝 ⊤) ∧
      Tendsto (fun n => rateE Fam y (root Fam (N n) (θ n) y z) (θ n y) /
        rateE Fam z (root Fam (N n) (θ n) y z) (θ n z)) atTop (𝓝 0) := by sorry

end BOLDSelect.Balance
