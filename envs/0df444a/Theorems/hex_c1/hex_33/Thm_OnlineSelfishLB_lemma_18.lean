-- Prove2me | Theorems.hex_c1.hex_33.Thm_OnlineSelfishLB_lemma_18
-- name    : OnlineSelfishLB.lemma_18
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:56:51.972712+00:00
-- url     : https://prove2.me/theorems/c1331f04-af1e-590b-8b17-4546f2490790
-- title:
--   Lemma 18: job-side truthful iff job-side monotone and the Myerson-type fee formula
-- statement:
--   For every valid randomized online algorithm $A$ and fee rule $Q$: the mechanism is job-side truthful if and only if (1) it is job-side monotone ($\sum_i x_{ij}(p)/s_i$ non-increasing in the report $p$ for every job and state) and (2) for every job $j$ and state (reported speeds, earlier positive reports, earlier outcomes; current completion times $C_i^{(j)}$) there is a constant $Q_j(0)$ such that for every report $p>0$
--   $$Q_j(p)=Q_j(0)-\sum_i\Big(C_i^{(j)}\big(x_{ij}(p)-x_{ij}(0)\big)+\tfrac1{s_i}\,p\,x_{ij}(p)\Big)+\int_0^p\sum_i\frac{x_{ij}(t)}{s_i}\,dt .$$
--
--   Differences from the source:
--   - encoding: a (randomized) online algorithm → OnlineAlg m: the law alloc b j pre past of job j's machine from the reported speeds, the reports of jobs 0..j and the earlier outcomes, with IsValid (probability vectors on positive reports); reason: online-ness (no dependence on later jobs) is enforced by the type; a randomized algorithm is exactly such a family of conditional laws
--   - reading: Q_j(0) in the fee formula → an existential constant Q0 (depending on the job's state, not on p); reason: footnote 15: Q_j(0) is chosen freely (to make fees nonnegative); reports are positive, so it is not a fee charged at a report
--   - encoding: ∑_i (1/s_i)(p·x_ij(p) − ∫_0^p x_ij(t)dt) → ∑_i (1/s_i)·p·x_ij(p) − ∫_0^p ∑_i x_ij(t)/s_i dt; reason: linearity of the integral; avoids requiring each x_ij separately integrable
--   - encoding: x_ij(0) → the algorithm's allocation at report 0 (a total function), a constant; reason: only the constant Q_j(0) + ∑_i C_i^(j) x_ij(0) matters
--   - reading: job j's completion time F_j and unit processing time with speeds s_i → computed with the reported speeds b_i; reason: the job sees the reported speeds; they are the true speeds when machines are truthful, which is the two-sided setting
--   - reading: 'after knowing the current load of every machine at its arrival' → every history: every positive report history pre and every outcome history past, including histories of probability zero; reason: the paper quantifies over the current state; Lemma 18 says 'given any current makespan C_i^(j)'
--   - encoding: m machines with private speeds s_i > 0, jobs with sizes p_j > 0 (model, p. 4) → machines Fin m with 0 < m, jobs Fin n (0-based); hypotheses ∀ i, 0 < s i and ∀ j, 0 < p j; reason: Lean convention for the model's domain; p_1 = 0 is outside the model (Algorithm 1's doubling loop would not terminate)
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Lemma 18, p. 34

import Mathlib
import Definitions.hex_07.hex_25.Def_OnlineSelfishLB_Mechanism

namespace OnlineSelfishLB

/-- **Lemma 18** (Wang, Xu and Zhang, *Online Selfish Load Balancing*, arXiv:2412.20711v3,
Lemma 18, p. 34). The mechanism `A` is truthful on the job side if and only if
(1) (job-side monotone) for each job `j` the expected unit processing time
`∑_i x_ij(p) / s_i` is non-increasing in its report `p`, and (2) for each job `j`, given the current
completion times `C_i^(j)`, the expected fee is
`Q_j(p) = Q_j(0) − ∑_i ( C_i^(j) (x_ij(p) − x_ij(0)) + (1/s_i)(p · x_ij(p) − ∫_0^p x_ij(t) dt) )`.

**Formalization Note.**
* `A` is any randomized online algorithm valid on positive reports, `fee` any job fee rule; `j` is
  0-based, `pre` the earlier reports, `past` the earlier outcomes and `C_i^(j)` is
  `curCompletion b pre past i`. Both properties quantify over every positive speed report, every
  positive history of reports and every history of outcomes, as job-side truthfulness does.
* Reports are positive. `Q_j(0)` is a constant of the formula, not a fee charged at report `0`
  (footnote 15: it is chosen to make fees nonnegative); it is the existential `Q0`, which may
  depend on the job's state but not on `p`. `x_ij(0)` is the allocation the algorithm (a total
  function) gives at report `0`, a constant.
* `∑_i (1/s_i) ∫_0^p x_ij(t) dt` is written `∫_0^p ∑_i x_ij(t)/s_i dt` (linearity of the integral);
  this does not require each `x_ij` separately to be integrable. -/
theorem lemma_18 {m : ℕ} (A : OnlineAlg m) (hA : IsValid A) (fee : JobFee m) :
    JobTruthful A fee ↔
      JobMonotone A ∧
        ∀ b : Fin m → ℝ, (∀ i, 0 < b i) → ∀ (j : ℕ) (pre : Fin j → ℝ), (∀ k, 0 < pre k) →
          ∀ past : Fin j → Fin m, ∃ Q0 : ℝ, ∀ p : ℝ, 0 < p →
            fee b j (Fin.snoc pre p) past =
              Q0 - (∑ i, (curCompletion b pre past i *
                    (A.alloc b j (Fin.snoc pre p) past i - A.alloc b j (Fin.snoc pre 0) past i) +
                  1 / b i * (p * A.alloc b j (Fin.snoc pre p) past i))) +
                ∫ t in (0 : ℝ)..p, unitTime A b j pre past t := by sorry

end OnlineSelfishLB
