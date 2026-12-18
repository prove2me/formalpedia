-- Prove2me | Theorems.hex_84.hex_a6.Thm_OnlineSelfishLB_theorem_3
-- name    : OnlineSelfishLB.theorem_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:46:55.303494+00:00
-- url     : https://prove2.me/theorems/84a632ac-de39-5852-8c22-59076db7d5f3
-- title:
--   Theorem 3: Algorithm 2 (online Nisan–Ronen) is truthful, m-competitive (makespan) and m^{1−1/q}-competitive (ℓq)
-- statement:
--   For every $m\ge2$ unrelated machines and every number $k$ of jobs: Algorithm 2 with its payments is truthful (for every positive declaration of the other machines, declaring the true processing times maximizes a machine's payment minus true processing time); at truthful positive processing times its makespan is at most $m$ times the makespan of every allocation; and for every $q\ge1$ the $\ell_q$ norm of its machine completion times is at most $m^{1-1/q}$ times that of every allocation.
--
--   Differences from the source:
--   - reading: private processing times p_ij (sign not stated) → positive processing times (AlgMechDesign.MinWork.IsType); reason: processing times of the model are positive (p. 4); the published Nisan–Ronen model uses the same domain
--   - reading: truthful for machines reporting on each job's arrival → AlgMechDesign.MinWork.IsTruthful of the per-job rule (fixed declarations of the others); reason: job j's machine and payment depend only on the reports at its arrival; against fixed reports of the others an adaptive strategy is one row of declarations (p. 22: 'whether or not the machines know future jobs, their behavior remains the same')
--   - encoding: Algorithm 2 for m machines → 2 ≤ m; reason: the second-shortest time (line 2) is undefined for m = 1; only an undefined case is excluded
--   - encoding: ties among shortest times (unspecified) → smallest index; reason: any fixed rule
--   - encoding: competitive ratio against OPT → against every allocation y; reason: equivalent: OPT is attained by some allocation
--   - reading: ℓq norm objective (q unrestricted in the statement) → every real q ≥ 1; reason: ℓq norms are defined for q ≥ 1; the proof uses Hölder for q > 1 and q = 1 is exact
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Theorem 3, p. 22

import Mathlib
import Definitions.hex_fd.hex_6f.Def_OnlineSelfishLB_Model
import Definitions.hex_0d.hex_19.Def_OnlineSelfishLB_Unrelated

namespace OnlineSelfishLB

/-- **Theorem 3** (Wang, Xu and Zhang, *Online Selfish Load Balancing*, arXiv:2412.20711v3,
Theorem 3, p. 22). Algorithm 2 is truthful for selfish machines and achieves a competitive ratio of
`m` for the makespan objective and `m^{1−1/q}` for the ℓq norm objective.

On `m ≥ 2` unrelated machines and any number `k` of jobs: Algorithm 2 (each job to a machine with
the shortest reported time, which is paid the second-shortest reported time) is truthful; at
truthful (positive) reports its makespan is at most `m` times the makespan of every allocation; and
for every `q ≥ 1` its ℓq norm of machine completion times is at most `m^{1−1/q}` times that of every
allocation.

**Formalization Note.**
* Model, utilities and truthfulness are the published `AlgMechDesign.MinWork` ones (`load`,
  `makespan`, `IsTruthful`): processing times are positive, and truthfulness is dominance of the
  true declarations for every positive declaration of the other machines. Algorithm 2 decides job
  `j` from the reports made at its arrival only, so this is truthfulness of the online mechanism
  (an adaptive strategy of a machine against fixed reports of the others is one row of
  declarations).
* `m ≥ 2` is needed for the second-shortest time of line 2 (Algorithm 2 is undefined for `m = 1`).
* Ties for the shortest time go to the smallest index (any fixed rule).
* The competitive ratio is against every (offline) allocation `y`, hence against `OPT`. Completion
  times on unrelated machines are the loads `∑_{j : x(j) = i} t_ij`. -/
theorem theorem_3 (m k : ℕ) [NeZero m] (hm : 2 ≤ m) :
    AlgMechDesign.MinWork.IsTruthful (alg2Alloc (m := m) (k := k)) alg2Pay ∧
      (∀ t : Fin m → Fin k → ℝ, AlgMechDesign.MinWork.IsType t → ∀ y : Fin k → Fin m,
        AlgMechDesign.MinWork.makespan t (alg2Alloc t) ≤
          (m : ℝ) * AlgMechDesign.MinWork.makespan t y) ∧
      ∀ q : ℝ, 1 ≤ q → ∀ t : Fin m → Fin k → ℝ, AlgMechDesign.MinWork.IsType t → ∀ y : Fin k → Fin m,
        lqNorm q (AlgMechDesign.MinWork.load t (alg2Alloc t)) ≤
          (m : ℝ) ^ (1 - 1 / q) * lqNorm q (AlgMechDesign.MinWork.load t y) := by sorry

end OnlineSelfishLB
