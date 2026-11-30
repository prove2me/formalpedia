-- Prove2me | Theorems.hex_57.hex_fb.Thm_MLAMaxDelay_RandomizedTimer_rc_dp_correct
-- name    : MLAMaxDelay.RandomizedTimer.rc_dp_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:44:40.55834+00:00
-- url     : https://prove2.me/theorems/57fb9e64-6a20-5871-87b5-2e61eff5fd35
-- title:
--   Algorithm 1 minimizes over consecutive-epoch partitions and realizes its value
-- statement:
--   Algorithm 1 is correct on every input $I$ with $n$ epochs: the schedule it returns is feasible, its actual cost equals the returned value $F(n)$, the value is the cost of some partition of $[0,n)$ into consecutive epoch blocks, and it is at most the cost of every such partition:
--
--   $$F(n)=\min_{\text{consecutive partitions}}\ \sum_{[p,q)}\bigl(C(p,q)+a_{q-1}-a_p\bigr).$$
--
--   **Formalization Note** Epoch intervals are zero-based and half-open: the block $[p,q)$ consists of the epochs $p,\dots,q-1$, and its cost is $C(p,q)+a_{q-1}-a_p$ with $a_i$ = `epochTime I i`.
-- source:
--   Lu, Ren, Liu, Tang, Online Multi-Level Aggregation with Maximum Delay, STOC 2027 submission #217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/217.pdf, Algorithm 1 and proof of Theorem 3.2, pp. 5-7

import Definitions.hex_08.hex_b0.Def_MLAMaxDelay_RandomizedTimer_Potential

namespace MLAMaxDelay.RandomizedTimer

theorem rc_dp_correct {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) :
    Feasible T I (offlineAlgorithm T I).schedule ∧
    rawCost T I (offlineAlgorithm T I).schedule = (offlineAlgorithm T I).value ∧
    (∃ L : List EpochBlock, PartitionsInterval 0 (epochs I).length L ∧
      (offlineAlgorithm T I).value = (L.map (fun b => intervalC T I b.1 b.2 + epochTime I (b.2-1) - epochTime I b.1)).sum) ∧
    ∀ L : List EpochBlock, PartitionsInterval 0 (epochs I).length L →
      (offlineAlgorithm T I).value ≤ (L.map (fun b => intervalC T I b.1 b.2 + epochTime I (b.2-1) - epochTime I b.1)).sum := by sorry

end MLAMaxDelay.RandomizedTimer
