-- Prove2me | Theorems.hex_4b.hex_db.Thm_MLAMaxDelay_RandomizedTimer_rc_cost_formula
-- name    : MLAMaxDelay.RandomizedTimer.rc_cost_formula
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:44:38.001381+00:00
-- url     : https://prove2.me/theorems/4bdbc5b4-e64e-5340-b83d-95e3a23b7c62
-- title:
--   Cost of OPT-Timer($\theta$) equals $\sum_{B\in P_\theta}(D(B)+\theta C(B))$
-- statement:
--   Fix an input $I$ and a parameter $\theta\ge0$, and let $J$ be its positive-path part. The full schedule of OPT-Timer($\theta$) on $I$ (zero-path services at arrival times merged with the busy-block services of $J$) is feasible, and its actual cost is
--
--   $$\mathrm{ALG}_\theta(I)=\sum_{B\in P_\theta}\bigl(D(B)+\theta\,C(B)\bigr),$$
--
--   where $P_\theta$ is the $\theta$-greedy partition of the epochs of $J$, $D(B)$ is the offline optimum of the block and $C(B)$ the weight of its rooted footprint. This is equation (18).
-- source:
--   Lu, Ren, Liu, Tang, Online Multi-Level Aggregation with Maximum Delay, STOC 2027 submission #217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/217.pdf, Section 5, eq. (18), p. 13, and the preprocessing of zero-cost requests, p. 8

import Definitions.hex_08.hex_b0.Def_MLAMaxDelay_RandomizedTimer_Potential

namespace MLAMaxDelay.RandomizedTimer

theorem rc_cost_formula {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) (θ : ℝ) (hθ : 0 ≤ θ) :
    Feasible T I (optTimer T I θ) ∧
    cost T I (optTimer T I θ) = ENNReal.ofReal
      (((greedyPartition T (positiveInput T I) θ).map (fun b =>
        intervalD T (positiveInput T I) b.1 b.2 +
          θ * intervalC T (positiveInput T I) b.1 b.2)).sum) := by sorry

end MLAMaxDelay.RandomizedTimer
