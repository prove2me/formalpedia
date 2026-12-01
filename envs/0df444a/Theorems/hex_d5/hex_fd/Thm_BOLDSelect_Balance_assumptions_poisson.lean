-- Prove2me | Theorems.hex_d5.hex_fd.Thm_BOLDSelect_Balance_assumptions_poisson
-- name    : BOLDSelect.Balance.assumptions_poisson
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T04:35:51.910173+00:00
-- url     : https://prove2.me/theorems/d5fdf231-a10e-56e2-9553-d88482e0931b
-- title:
--   Poisson families satisfy Assumptions 1–3 and the curvature condition
-- statement:
--   Poisson sampling distributions satisfy Assumptions 1, 2 and 3 of the source on any intervals $H_x=[a_x,b_x]$ with $a_x>0$, and the derivative $D_x$ has positive, continuous curvature.
--
--   For $\theta>0$ let $F_x(\theta)$ be the Poisson law with mean $\theta$ (on $\mathbb R$); for $\theta\le0$, outside the parameter space, the member is the point mass at $\theta$. Let $0<a_x\le b_x$. Then:
--
--   1. every $F_x(\theta)$ is a probability measure;
--   2. Assumption 1 holds: for every $\varepsilon>0$ there is $c>0$ with $I_x(u;\theta)\ge c$ and, on the effective domain, $|D_x(u;\theta)|\ge c$, whenever $\theta\in H_x$ and $|u-\theta|>\varepsilon$;
--   3. Assumption 2 holds: $I_x$ and $D_x$ are continuous on the effective domain, and both are uniformly small near the diagonal over $\theta\in H_x$;
--   4. Assumption 3 holds with $C=1$, since $D_x(u;\theta)=\log(u/\theta)=-D_y(\theta;u)$;
--   5. $\partial_uD_x(u;\theta)=1/u>0$ on the effective domain $\{u>0,\theta>0\}$, continuous at the diagonal.
--
--   The source remarks that Assumption 3 "enables us to handle discrete distributions" (p. 3374) and that the assumptions "can be shown to hold on a variety of useful output distributions" (p. 3373). This theorem verifies them for the Poisson family, a discrete family besides the Bernoulli. The parameter-space convention used for the main theorem does not apply to the Poisson family, because $F_x(\mu_x)$ has an atom at $0$, where the rate function is finite but not differentiable.
--
--   **Formalization Note** The family is `Fam x θ = if 0 < θ then (poissonMeasure θ.toNNReal).map Nat.cast else dirac θ`. The rate function is $I_x(u;\theta)=u\log(u/\theta)-u+\theta$ for $u>0$ and $I_x(0;\theta)=\theta$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, Assumptions 1-3, pp. 3373-3374 (A3 'enables us to handle discrete distributions'; 'all four can be shown to hold on a variety of useful output distributions').

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem assumptions_poisson {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (a b : Fin M → ℝ) (ha : ∀ x, 0 < a x) (hab : ∀ x, a x ≤ b x) :
    (∀ x θ, IsProbabilityMeasure (Fam x θ)) ∧
    Assumption1 Fam a b ∧ Assumption2 Fam a b ∧ Assumption3 Fam ∧
    (∀ x, ∃ D2 : ℝ → ℝ → ℝ,
      (∀ θ u, (u, θ) ∈ effDom Fam x →
        HasDerivAt (fun v => rateD Fam x v θ) (D2 u θ) u ∧ 0 < D2 u θ) ∧
      ∀ q ∈ Ioi (0 : ℝ), ContinuousAt (fun p : ℝ × ℝ => D2 p.1 p.2) (q, q)) := by sorry

end BOLDSelect.Balance
