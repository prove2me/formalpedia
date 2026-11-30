-- Prove2me | Theorems.hex_bd.hex_58.Thm_MLAMaxDelay_RandomizedTimer_rc_intervalD_partition
-- name    : MLAMaxDelay.RandomizedTimer.rc_intervalD_partition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:44:52.720159+00:00
-- url     : https://prove2.me/theorems/bd5867ea-c815-5349-bcdd-b42635c14c42
-- title:
--   Interval optimum $D(i,j)$ is the minimum over consecutive-epoch partitions
-- statement:
--   For every input $I$ and epoch indices $i\le j\le n$, the offline optimum $D(i,j)$ of the subinstance consisting of the epochs $i,\dots,j-1$ equals the minimum, over partitions of $[i,j)$ into consecutive nonempty epoch blocks, of
--
--   $$\sum_{[p,q)}\bigl(C(p,q)+a_{q-1}-a_p\bigr),$$
--
--   and this minimum is attained. (For $i=j$ the subinstance is empty and $D(i,i)=0$.) This is the structural statement behind recurrence (2).
--
--   **Formalization Note** Epoch intervals are zero-based and half-open: the block $[p,q)$ consists of the epochs $p,\dots,q-1$, and its cost is $C(p,q)+a_{q-1}-a_p$ with $a_i$ = `epochTime I i`.
-- source:
--   Lu, Ren, Liu, Tang, Online Multi-Level Aggregation with Maximum Delay, STOC 2027 submission #217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/217.pdf, Proposition 3.1 and Theorem 3.2, pp. 6-7

import Definitions.hex_08.hex_b0.Def_MLAMaxDelay_RandomizedTimer_Potential

namespace MLAMaxDelay.RandomizedTimer

theorem rc_intervalD_partition {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) (i j : ℕ)
    (hij : i ≤ j) (hjn : j ≤ (epochs I).length) :
    (∀ L : List EpochBlock, PartitionsInterval i j L →
      intervalD T I i j ≤ (L.map (fun b => intervalC T I b.1 b.2 + epochTime I (b.2-1) - epochTime I b.1)).sum) ∧
    ∃ L : List EpochBlock, PartitionsInterval i j L ∧
      intervalD T I i j = (L.map (fun b => intervalC T I b.1 b.2 + epochTime I (b.2-1) - epochTime I b.1)).sum := by sorry

end MLAMaxDelay.RandomizedTimer
