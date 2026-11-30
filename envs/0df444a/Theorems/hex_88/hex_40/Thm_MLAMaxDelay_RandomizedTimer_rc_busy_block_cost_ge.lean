-- Prove2me | Theorems.hex_88.hex_40.Thm_MLAMaxDelay_RandomizedTimer_rc_busy_block_cost_ge
-- name    : MLAMaxDelay.RandomizedTimer.rc_busy_block_cost_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:44:38.031057+00:00
-- url     : https://prove2.me/theorems/88404c2c-d934-5bf0-9fb2-579bd434245d
-- title:
--   Busy-block cost of OPT-Timer($\theta$) for every $\theta\ge 0$
-- statement:
--   This is Lemma 4.3 (with the event/greedy correspondence of p. 11) for every parameter $\theta\ge 0$, not only $\theta\le1$.
--
--   Let $J$ be the positive-path part of an input $I$ (requests whose root path has positive weight) and run the busy-block timer of OPT-Timer($\theta$) on $J$. Then:
--
--   1. the produced service schedule is feasible for $J$;
--   2. for every completed block $B$, its service time is no earlier than the latest arrival in $B$, the $k$-th service of the actual trace clears exactly the $k$-th block $B$, and its charge equals $$D(B)+\theta\,C(B),$$ where $D(B)$ is the offline optimum of the requests of $B$ and $C(B)=\kappa(B)$ is the weight of their rooted footprint;
--   3. the blocks are exactly the blocks of the $\theta$-greedy partition of the epochs, with timer value $a_i+h_\theta(i,j)$ for the block $[i,j)$, where $h_\theta=D-(1-\theta)C$;
--   4. the $\theta$-greedy partition is weakly $\theta$-greedy and satisfies the strict rejection cuts (7).
--
--   The proof in the paper uses only $\theta\ge0$ (monotonicity of the deadline), so the statement holds for all nonnegative parameters.
-- source:
--   Lu, Ren, Liu, Tang, Online Multi-Level Aggregation with Maximum Delay, STOC 2027 submission #217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/217.pdf, Lemma 4.3, p. 10, and the discussion of eq. (7), p. 11

import Definitions.hex_08.hex_b0.Def_MLAMaxDelay_RandomizedTimer_Potential

namespace MLAMaxDelay.RandomizedTimer

theorem rc_busy_block_cost_ge {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) (θ : ℝ) (hθ0 : 0 ≤ θ) :
    let J := positiveInput T I
    let P := timerBlocks T J θ
    Feasible T J (timerServices T J θ) ∧
    (∀ k : ℕ, k < P.length →
      ∃ b : TimedBatch, P[k]? = some b ∧ lastArrival J b.batch ≤ b.time ∧
        ∃ e : Service V × Finset ℕ × ℝ,
          (trace T J (timerServices T J θ))[k]? = some e ∧
          e.2.1 = b.batch ∧ e.2.2 =
            optimumReal T (restrictInput J b.batch) + θ * kappa T J b.batch) ∧
    P = (greedyPartition T J θ).map (fun b =>
      ⟨intervalRequests J b.1 b.2, epochTime J b.1 + intervalH T J θ b.1 b.2⟩) ∧
    WeaklyGreedy T J θ 0 (epochs J).length (greedyPartition T J θ) ∧
    StrictCuts T J θ (greedyPartition T J θ) := by sorry

end MLAMaxDelay.RandomizedTimer
