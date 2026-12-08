-- Prove2me | Theorems.hex_aa.hex_dd.Thm_BOLDSelect_Balance_expected_proportion_tendsto_of_ae
-- name    : BOLDSelect.Balance.expected_proportion_tendsto_of_ae
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T21:01:23.87548+00:00
-- url     : https://prove2.me/theorems/aadd22e9-843d-5fd0-ad97-3c7911bacfe9
-- title:
--   Almost-sure convergence of sampling proportions implies convergence of expected proportions
-- statement:
--   Almost-sure convergence of sampling proportions implies convergence of the expected proportions.
--
--   Let $x^0,x^1,\dots$ be measurable allocation decisions among $M$ alternatives on a probability space, and write $N^n_x$ for the number of samples assigned to $x$ in the first $n$ stages. If there is a deterministic vector $\alpha$ such that, almost surely,
--
--   $$
--   \frac{N^n_x}{n}\longrightarrow\alpha_x\qquad\text{for every }x,
--   $$
--
--   then for every alternative $x$,
--
--   $$
--   \lim_{n\to\infty}\mathbb E\Big[\frac{N^n_x}{n}\Big]=\alpha_x .
--   $$
--
--   The paper's main conclusion is that BOLD learns the optimal allocation with probability 1 (Section 4, p. 3373). This lemma converts any such almost-sure statement into a statement about the average fraction of the simulation budget that is spent on each alternative.
--
--   **Formalization Note** The decisions `X n` are assumed measurable, so that $N^n_x$ is a random variable. At $n=0$ the ratio is $0/0=0$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2: sample sizes N^n_x and allocation alpha, pp. 3369-3370; Section 4: 'BOLD learns the solution to (5)-(6), with probability 1', p. 3373

import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem expected_proportion_tendsto_of_ae {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Fin M) (hXm : ∀ n, Measurable (X n)) (α : Fin M → ℝ)
    (h : ∀ᵐ ω ∂P, ∀ x : Fin M,
      Tendsto (fun n => (sampleCount (fun m => X m ω) n x : ℝ) / n) atTop (𝓝 (α x)))
    (x : Fin M) :
    Tendsto (fun n => ∫ ω, (sampleCount (fun m => X m ω) n x : ℝ) / n ∂P) atTop (𝓝 (α x)) := by sorry

end BOLDSelect.Balance
