-- Prove2me | Theorems.hex_95.hex_7f.Thm_MLAMaxDelay_RandomizedTimer_rc_greedy_fiber_measurable
-- name    : MLAMaxDelay.RandomizedTimer.rc_greedy_fiber_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:44:38.188626+00:00
-- url     : https://prove2.me/theorems/957f0a55-8a83-5677-9868-7b8314c662fc
-- title:
--   Level sets of $\theta\mapsto P_\theta$ are measurable
-- statement:
--   For a fixed input $I$ and every list $P$ of epoch blocks, the set of parameters $\theta\in\mathbb R$ whose $\theta$-greedy partition equals $P$ is Borel measurable.
--
--   The greedy partition depends on $\theta$ only through finitely many affine acceptance tests (20), so $\theta\mapsto P_\theta$ is a step function.
-- source:
--   Lu, Ren, Liu, Tang, Online Multi-Level Aggregation with Maximum Delay, STOC 2027 submission #217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/217.pdf, Section 5, eq. (20) and the breakpoint discussion, p. 13

import Definitions.hex_08.hex_b0.Def_MLAMaxDelay_RandomizedTimer_Potential

namespace MLAMaxDelay.RandomizedTimer

theorem rc_greedy_fiber_measurable {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) (P : List EpochBlock) :
    MeasurableSet {θ : ℝ | greedyPartition T I θ = P} := by sorry

end MLAMaxDelay.RandomizedTimer
