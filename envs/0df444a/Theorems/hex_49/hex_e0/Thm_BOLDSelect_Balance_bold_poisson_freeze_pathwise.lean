-- Prove2me | Theorems.hex_49.hex_e0.Thm_BOLDSelect_Balance_bold_poisson_freeze_pathwise
-- name    : BOLDSelect.Balance.bold_poisson_freeze_pathwise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T19:56:10.227847+00:00
-- url     : https://prove2.me/theorems/49e06775-3145-550a-8b49-9153470713be
-- title:
--   Poisson BOLD: a zero first observation freezes an alternative after one sample (pathwise)
-- statement:
--   This is a deterministic freeze lemma for BOLD with Poisson outputs: a single zero observation can stop an alternative from ever being sampled again.
--
--   Consider $M>2$ alternatives with the Poisson family of output laws. Let $w_x(k)$ be the $(k+1)$-st observation of alternative $x$, and let $x^0,x^1,\dots$ be a run of BOLD (Figure 1) on these observations, started from an initial vector $\theta^0$ with all $\theta^0_x>0$. Assume:
--
--   1. all observations are nonnegative, $w_x(k)\ge0$;
--   2. the first observation of $z$ is zero, $w_z(0)=0$;
--   3. the first observation of every other alternative is positive, $w_y(0)>0$ for $y\ne z$.
--
--   Then
--
--   $$
--   N^n_z\le 1\qquad\text{for all } n .
--   $$
--
--   Here $N^n_z$ is the number of samples of $z$ among the first $n$ stages. The mechanism is as follows. Every $y\neq z$ keeps a positive sample mean forever, while $z$ has sample mean $0$ after its first sample. From then on $z$ is never the empirical leader. Whenever BOLD compares it in (12)–(13), the Poisson rate at a zero mean is infinite away from $0$. So either the $z$-term of (12) is infinite and the leader is sampled, or $\Gamma_{b,z}=\infty$ and $z$ loses the argmin (13) to a third alternative with a finite rate. This lemma is the pathwise core of the Poisson counterexamples to Theorems 1, 2 and 4.
--
--   **Formalization Note** The family is $\theta\mapsto\mathrm{Poisson}(\theta)$ pushed forward to $\mathbb R$, with a Dirac mass at $\theta\le0$. `IsBOLD` allows arbitrary tie-breaking, so the conclusion holds for every admissible run.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, BOLD Figure 1 and conditions (10), (12), (13), p. 3372; Section 4: Theorem 1 and its proof outline, p. 3374; Poisson family

import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_poisson_freeze_pathwise {M : ℕ} (hM : 2 < M) (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (w : Fin M → ℕ → ℝ) (hw : ∀ x k, 0 ≤ w x k)
    (xs : ℕ → Fin M) (hxs : IsBOLD Fam θ0 w xs) (z : Fin M) (hz : w z 0 = 0)
    (hy : ∀ y, y ≠ z → 0 < w y 0) : ∀ n, sampleCount xs n z ≤ 1 := by sorry

end BOLDSelect.Balance
