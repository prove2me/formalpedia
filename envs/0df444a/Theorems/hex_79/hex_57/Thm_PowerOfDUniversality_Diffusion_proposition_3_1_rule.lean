-- Prove2me | Theorems.hex_79.hex_57.Thm_PowerOfDUniversality_Diffusion_proposition_3_1_rule
-- name    : PowerOfDUniversality.Diffusion.proposition_3_1_rule
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:13:16.231712+00:00
-- url     : https://prove2.me/theorems/79572b12-2e9e-5977-967e-a6dbef3cc00a
-- title:
--   Proposition 3.1: deterministic ordering $\sum_{i\ge m}Q^A_i+L^A\le\sum_{i\ge m}Q^B_i+L^B$ of stack ensembles
-- statement:
--   Consider two ensembles $A$ and $B$, each consisting of $N$ stacks (servers with their queues) of maximum height $b\in\mathbb N\cup\{\infty\}$, always arranged in nondecreasing order of their heights. Write $Q^\Pi_i$ for the number of stacks of height at least $i$ in ensemble $\Pi$, and $L^\Pi$ for the number of items discarded so far (items added to a stack that already holds $b$ items). The two ensembles start from occupancy states $Q^A(0)$, $Q^B(0)$ with no discarded items. They are driven by a common sequence of events. At each of the first $n$ events they follow **Rule$(n_A,n_B,k)$**: either an item is removed from the $k$-th ordered stack in both ensembles (if nonempty), with $k\in\{1,\dots,N\}$, or an item is added to the $n_A$-th ordered stack in $A$ and to the $n_B$-th ordered stack in $B$, with
--   $$1\le n_A\le n_B\le N .$$
--
--   **Proposition 3.1.** If
--   $$\sum_{i\ge m}Q_i^A(0)\le\sum_{i\ge m}Q_i^B(0)\qquad\text{for all }m\ge1,$$
--   then after each of the first $n$ events
--   $$\sum_{i\ge m}Q_i^A+L^A\le\sum_{i\ge m}Q_i^B+L^B\qquad\text{for all }m\ge1 .$$
--
--   In words: if arriving items are always placed weakly to the left in $A$, and items are always removed from the same ordered stack, then the total size of the highest horizontal bars plus the number of discarded items is never larger in $A$ than in $B$. Under the S-coupling this yields the stochastic ordering of Proposition 3.2 and the sandwich bounds of Corollary 3.3 between JSQ, any scheme of the class CJSQ$(n)$, and MJSQ$(n)$.
--
--   **Formalization Note** Events are the marks of the uniformized clock, and the two ensembles run the mark-based dispatch rules `posA`, `posB` (`stateAfterRule`); $L$ is `lossAfterRule`. The tail sums $\sum_{i\ge m}$ are written as sums over $m\le i<K$ for any $K$ beyond the support of the states. The paper states the ordering for $m\le b$; for $m>b$ it reads $L^A\le L^B$, which is part of the same induction.
-- source:
--   Mukherjee, Borst, van Leeuwaarden & Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, §3.1, p. 12, Proposition 3.1 (eq. (3.1)) and its proof, with updates (3.2)-(3.3)

import Mathlib
import Definitions.hex_2d.hex_89.Def_PowerOfDUniversality_Diffusion_Loss

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion

/-- **Proposition 3.1** (deterministic ordering of stack ensembles; Mukherjee, Borst,
van Leeuwaarden & Whiting, arXiv:1612.00723v2, p. 12), in the uniformized construction. Two
ensembles `A`, `B` of `N` stacks with buffer `b` start from occupancy states `QA`, `QB` and are
driven by the same marks `M`. At each of the first `n` events they follow Rule(`n_A`, `n_B`, `k`):
an arrival is added to the ordered stack `posA (M r)` in `A` and `posB (M r)` in `B`, with
`1 ≤ posA ≤ posB ≤ N`, and a departure removes an item from the same ordered stack `k ∈ {1, …, N}`
in both. If `∑_{i ≥ m} Q^A_i ≤ ∑_{i ≥ m} Q^B_i` for all `m ≥ 1` initially, then after `n` events
`∑_{i ≥ m} Q^A_i + L^A ≤ ∑_{i ≥ m} Q^B_i + L^B` for all `m ≥ 1`, where `L` counts discarded
tasks. Tails are written as sums over `[m, K)` with `K` beyond the support of the states. -/
theorem proposition_3_1_rule (b : ℕ∞) (N : ℕ) (posA posB : Mark → ℕ) (QA QB : ℕ → ℕ)
    (hA : IsOccupancy N b QA) (hB : IsOccupancy N b QB) (M : ℕ → Mark) (n : ℕ)
    (hM : ∀ r, 1 ≤ r → r ≤ n →
      ((M r).arrival = true → 1 ≤ posA (M r) ∧ posA (M r) ≤ posB (M r) ∧ posB (M r) ≤ N) ∧
      ((M r).arrival = false → 1 ≤ (M r).pos ∧ (M r).pos ≤ N))
    (h0 : ∀ m K, 1 ≤ m → (∀ i, K ≤ i → QA i = 0 ∧ QB i = 0) →
      ∑ i ∈ Finset.Ico m K, QA i ≤ ∑ i ∈ Finset.Ico m K, QB i)
    (m K : ℕ) (hm : 1 ≤ m)
    (hK : ∀ i, K ≤ i → stateAfterRule b N posA QA M n i = 0 ∧
      stateAfterRule b N posB QB M n i = 0) :
    ∑ i ∈ Finset.Ico m K, stateAfterRule b N posA QA M n i + lossAfterRule b N posA QA M n ≤
      ∑ i ∈ Finset.Ico m K, stateAfterRule b N posB QB M n i + lossAfterRule b N posB QB M n := by
  sorry

end PowerOfDUniversality.Diffusion
