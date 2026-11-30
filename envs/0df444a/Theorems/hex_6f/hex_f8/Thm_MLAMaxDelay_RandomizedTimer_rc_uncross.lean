-- Prove2me | Theorems.hex_6f.hex_f8.Thm_MLAMaxDelay_RandomizedTimer_rc_uncross
-- name    : MLAMaxDelay.RandomizedTimer.rc_uncross
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:44:40.713692+00:00
-- url     : https://prove2.me/theorems/6ff86b10-61a9-5950-a32d-3c9f495576ce
-- title:
--   Uncrossing: some consecutive-epoch partition is no costlier than any partition
-- statement:
--   Let $\Pi$ be any partition of the request occurrences of an input $I$ into nonempty batches. Then there is a partition of the epoch range $[0,n)$ into consecutive nonempty blocks $[p,q)$ whose total cost is at most the ideal cost of $\Pi$:
--
--   $$\sum_{[p,q)}\bigl(C(p,q)+a_{q-1}-a_p\bigr)\le\sum_{B\in\Pi}\varphi(B).$$
--
--   This is the temporal uncrossing argument of Proposition 3.1: batches with intersecting arrival intervals can be merged without increasing the ideal cost, and a partition with pairwise disjoint intervals consists of consecutive complete epochs.
--
--   **Formalization Note** Epoch intervals are zero-based and half-open: the block $[p,q)$ consists of the epochs $p,\dots,q-1$, and its cost is $C(p,q)+a_{q-1}-a_p$ with $a_i$ = `epochTime I i`.
-- source:
--   Lu, Ren, Liu, Tang, Online Multi-Level Aggregation with Maximum Delay, STOC 2027 submission #217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/217.pdf, proof of Proposition 3.1, p. 6

import Definitions.hex_08.hex_b0.Def_MLAMaxDelay_RandomizedTimer_Potential

namespace MLAMaxDelay.RandomizedTimer

theorem rc_uncross {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) (P : Finset (Finset ℕ))
    (hP : IsPartition I P) :
    ∃ L : List EpochBlock, PartitionsInterval 0 (epochs I).length L ∧
      (L.map (fun b => intervalC T I b.1 b.2 + epochTime I (b.2-1) - epochTime I b.1)).sum ≤ ∑ B ∈ P, idealCost T I B := by sorry

end MLAMaxDelay.RandomizedTimer
