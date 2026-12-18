-- Prove2me | Theorems.hex_94.hex_f2.Thm_DynamicPFClustering_theorem_5_1
-- name    : DynamicPFClustering.theorem_5_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:48.128946+00:00
-- url     : https://prove2.me/theorems/94f2dd2b-48f5-58b1-8247-91d48dcd8806
-- title:
--   Theorem 5.1 — dynamic proportionally fair clustering with recourse two (corrected: nonempty fully dynamic rounds)
-- statement:
--   Let $k>0$, let the initial population be nonempty, and let the feasible set contain $k$ distinct centers. With $\beta=2$, every incremental and every fully dynamic update stream from the initial population is followed by some Recourse2Dynamic execution. In every incremental execution, the initial solution and the solution after every round have exactly $k$ centers and are $(1,18)$-PF at threshold $\lceil|N|/k\rceil$, and each round has recourse at most two. In every fully dynamic execution, every round keeps exactly $k$ centers with recourse at most two, and the initial solution and the solution after every round with nonempty population are $(1+3/\lceil|N|/k\rceil,18)$-PF at threshold $\lceil|N|/k\rceil$.
--
--   Differences from the source:
--   - correction: the fully dynamic PF clause is asserted at rounds with nonempty population, excluding only the boundary where the printed $1+3/\lceil|N|/k\rceil$ divides by zero; the $k$-center and recourse clauses hold at every round.
--   - encoding: the source's nonempty initial population, positive $k$, and ability to form a $k$-center solution are explicit; existence of an execution on every update stream prevents a vacuous transition-system theorem. Recourse counts removed and added centers separately, and Algorithm 5's constant is the literal specialization $\beta=2$.
-- source:
--   arXiv:2612.10239v1, Theorem 5.1, p. 20 (PDF 20)

import Definitions.hex_68.hex_00.Def_DynamicPFClustering_Dynamic

set_option autoImplicit false

namespace DynamicPFClustering

/-- Theorem 5.1, arXiv:2612.10239v1, p. 20.  The fully dynamic PF clause is asserted at
nonempty rounds, the boundary on which the printed factor is defined; the `k`-center and
recourse clauses hold at every round.  Every adversarial update stream from `N0` is followed by
some execution. -/
theorem theorem_5_1 {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]
    (P : Problem Agent X) (k : ℕ) (N0 : Population Agent)
    (hk : 0 < k) (hN0 : N0.Nonempty)
    (henough : ∃ C : CenterSet X, P.IsCenterSolution C k) :
    (∀ Nseq : ℕ → Population Agent, Nseq 0 = N0 → IsIncrementalStream Nseq →
      ∃ inc : DynamicExecution P .incremental k,
        inc.beta = 2 ∧ ∀ t, (inc.round t).before.population = Nseq t) ∧
    (∀ inc : DynamicExecution P .incremental k,
      inc.beta = 2 → (inc.round 0).before.population = N0 →
        (P.IsCenterSolution (inc.round 0).before.centers k ∧
          P.SatisfiesPF (inc.round 0).before.population (inc.round 0).before.centers
            1 18 (Problem.proportionalThreshold (inc.round 0).before.population k)) ∧
        ∀ t,
          P.IsCenterSolution (inc.round t).after.centers k ∧
          RecourseAtMost 2 (inc.round t).before.centers (inc.round t).after.centers ∧
          P.SatisfiesPF (inc.round t).after.population (inc.round t).after.centers
            1 18 (Problem.proportionalThreshold (inc.round t).after.population k)) ∧
    (∀ Nseq : ℕ → Population Agent, Nseq 0 = N0 → IsFullyDynamicStream Nseq →
      ∃ full : DynamicExecution P .fullyDynamic k,
        full.beta = 2 ∧ ∀ t, (full.round t).before.population = Nseq t) ∧
    (∀ full : DynamicExecution P .fullyDynamic k,
      full.beta = 2 → (full.round 0).before.population = N0 →
        (P.IsCenterSolution (full.round 0).before.centers k ∧
          P.SatisfiesPF (full.round 0).before.population (full.round 0).before.centers
            (1 + 3 / (Problem.proportionalThreshold (full.round 0).before.population k : ℝ)) 18
            (Problem.proportionalThreshold (full.round 0).before.population k)) ∧
        ∀ t,
          P.IsCenterSolution (full.round t).after.centers k ∧
          RecourseAtMost 2 (full.round t).before.centers (full.round t).after.centers ∧
          ((full.round t).after.population.Nonempty →
            P.SatisfiesPF (full.round t).after.population (full.round t).after.centers
              (1 + 3 / (Problem.proportionalThreshold (full.round t).after.population k : ℝ)) 18
              (Problem.proportionalThreshold (full.round t).after.population k))) := by sorry

end DynamicPFClustering
