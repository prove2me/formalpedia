-- Prove2me | Theorems.hex_9e.hex_9b.Thm_OneRoundORAM_partition_restricted
-- name    : OneRoundORAM.partition_restricted
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-29T18:26:05.609467+00:00
-- url     : https://prove2.me/theorems/9e9b39bd-e71f-58b7-a489-1bf84e1cc89a
-- title:
--   Partition-restricted multi-round ORAM
-- statement:
--   There is an absolute constant $C>0$ with the following property. Take a $k$-round balls-in-bins ORAM scheme whose non-ball blocks are $0$-bit strings, so that $B_2 = B_1 \cup \{\bot\}$. Let $B_1$ be finite, $\mathrm{RSp}$ finite and nonempty, and let $s = m + r\log_2(|B_1|+1)$ be the state size. Suppose $|B_1| \ge N_1 \ge 3\cdot 10^7$, the scheme has amortized overhead $p$ with $1 \le p < C\sqrt{N_1}$, it is $\ell$-partition-restricted, every list of operations has correctness advantage $< 0.001$, and every obliviousness adversary has advantage $< 0.15$. Then $$p\,(s + \ell\log_2 N_1) \;\ge\; C N_1.$$

import Mathlib
import Definitions.hex_80.hex_59.Def_OneRoundORAM

namespace OneRoundORAM

theorem partition_restricted : ∃ C : ℝ, 0 < C ∧
    ∀ {B₁ R : Type} [Fintype B₁] [Fintype R] [Nonempty R] (k N₁ N₂ m r ℓ : ℕ) (p : ℝ)
      (O : Scheme k B₁ (BBlock B₁ 0) (BState m r B₁) R N₁ N₂),
      O.IsBallsInBins → N₁ ≤ Fintype.card B₁ → 30 * 10 ^ 6 ≤ N₁ →
      O.AmortizedOverhead p → 1 ≤ p → p < C * Real.sqrt N₁ →
      O.PartitionRestricted ℓ →
      (∀ ops, O.corAdv ops < 0.001) →
      (∀ A : OblAdversary N₁ N₂ B₁, O.oblAdv A < 0.15) →
      C * N₁ ≤ p * (stateSize m r B₁ + ℓ * Real.logb 2 N₁) := by sorry

end OneRoundORAM
