-- Prove2me | Theorems.hex_8b.hex_69.Thm_MLAMaxDelay_RandomizedTimer_rc_neg_cost
-- name    : MLAMaxDelay.RandomizedTimer.rc_neg_cost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:44:37.928485+00:00
-- url     : https://prove2.me/theorems/8b690c1c-a44e-52cd-ae3f-d58fba3a0914
-- title:
--   OPT-Timer cost is constant for negative parameters
-- statement:
--   For a negative parameter $\theta<0$ the cost of the schedule produced by OPT-Timer($\theta$) on a fixed input $I$ does not depend on $\theta$: it equals the cost at $\theta=-1$. (If the positive-path part of $I$ is empty the schedule does not depend on $\theta$; otherwise the timer fires before the last positive requests arrive, so the schedule is infeasible and its cost is $+\infty$ for every $\theta<0$.)
--
--   This auxiliary fact is used only to establish measurability of $\theta\mapsto\mathrm{cost}(\mathrm{OPT\text{-}Timer}(\theta),I)$ on the whole real line.
-- source:
--   Lu, Ren, Liu, Tang, Online Multi-Level Aggregation with Maximum Delay, STOC 2027 submission #217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/217.pdf, Algorithm 2, p. 8 (behaviour outside the parameter range $[0,1]$)

import Definitions.hex_b1.hex_25.Def_MLAMaxDelay_RandomizedTimer_Timer

namespace MLAMaxDelay.RandomizedTimer

theorem rc_neg_cost {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) (θ : ℝ) (hθ : θ < 0) :
    cost T I (optTimer T I θ) = cost T I (optTimer T I (-1)) := by sorry

end MLAMaxDelay.RandomizedTimer
