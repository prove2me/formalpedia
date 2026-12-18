-- Prove2me | Theorems.hex_5e.hex_29.Thm_OnlineSelfishLB_lemma_2
-- name    : OnlineSelfishLB.lemma_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:56:50.149481+00:00
-- url     : https://prove2.me/theorems/5e2937a7-1c9e-5490-8f7f-e57787e13c4c
-- title:
--   Lemma 2: job-side implementable iff job-side monotone
-- statement:
--   For every number $m$ of related machines and every randomized online algorithm $A$ whose allocations are probability vectors on positive reports: $A$ is job-side implementable (some fee rule, charged on arrival, makes reporting the true size minimize every job's expected completion time plus fee given its state) if and only if $A$ is job-side monotone (the expected unit processing time $\sum_i x_{ij}/s_i$ is non-increasing in the job's positive reported size).
--
--   Differences from the source:
--   - encoding: a (randomized) online algorithm → OnlineAlg m: the law alloc b j pre past of job j's machine from the reported speeds, the reports of jobs 0..j and the earlier outcomes, with IsValid (probability vectors on positive reports); reason: online-ness (no dependence on later jobs) is enforced by the type; a randomized algorithm is exactly such a family of conditional laws
--   - encoding: random fees Q_j and payments P_i → the expected fee / expected payment (JobFee, MachinePay); reason: agents are risk-neutral (footnote 6, p. 3): utilities depend only on expectations
--   - reading: job j's completion time F_j and unit processing time with speeds s_i → computed with the reported speeds b_i; reason: the job sees the reported speeds; they are the true speeds when machines are truthful, which is the two-sided setting
--   - reading: 'after knowing the current load of every machine at its arrival' → every history: every positive report history pre and every outcome history past, including histories of probability zero; reason: the paper quantifies over the current state; Lemma 18 says 'given any current makespan C_i^(j)'
--   - encoding: m machines with private speeds s_i > 0, jobs with sizes p_j > 0 (model, p. 4) → machines Fin m with 0 < m, jobs Fin n (0-based); hypotheses ∀ i, 0 < s i and ∀ j, 0 < p j; reason: Lean convention for the model's domain; p_1 = 0 is outside the model (Algorithm 1's doubling loop would not terminate)
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Lemma 2, p. 5

import Mathlib
import Definitions.hex_07.hex_25.Def_OnlineSelfishLB_Mechanism

namespace OnlineSelfishLB

/-- **Lemma 2** (Wang, Xu and Zhang, *Online Selfish Load Balancing*, arXiv:2412.20711v3,
Lemma 2, p. 5; proof Appendix D, pp. 33–35). A (randomized) online algorithm is job-side
implementable if and only if it is job-side monotone.

**Formalization Note.** `A` is any randomized online algorithm valid on positive reports.
Job-side implementable: some job fee rule (fee charged on arrival, from the reported speeds, the
reports of jobs `0, …, j` and the earlier outcomes) makes reporting the true size minimize the
job's expected completion time plus fee, given the state at its arrival. Job-side monotone
(Definition 2): `∑_i x_ij / s_i` is non-increasing in the job's positive reported size. -/
theorem lemma_2 {m : ℕ} (A : OnlineAlg m) (hA : IsValid A) :
    JobImplementable A ↔ JobMonotone A := by sorry

end OnlineSelfishLB
