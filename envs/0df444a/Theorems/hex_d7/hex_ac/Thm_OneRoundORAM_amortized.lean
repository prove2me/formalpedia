-- Prove2me | Theorems.hex_d7.hex_ac.Thm_OneRoundORAM_amortized
-- name    : OneRoundORAM.amortized
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-29T18:25:54.238028+00:00
-- url     : https://prove2.me/theorems/d7aca044-dbef-5335-9ba6-2abbb474988b
-- title:
--   One-round ORAM with amortized overhead
-- statement:
--   There is an absolute constant $C>0$ with the following property. Take a one-round balls-in-bins ORAM scheme. Let $B_1$ be finite, $\mathrm{RSp}$ finite and nonempty, and let $s = m + r\log_2(|B_1|+1)$ be the state size. Suppose $|B_1| \ge N_1 \ge 3\cdot 10^7$, the scheme has amortized overhead $p \in \mathbb{R}$ with $1 \le p < C\sqrt{N_1}$, every list of operations has correctness advantage $< 0.001$, and every obliviousness adversary has advantage $< 0.15$. Then $p\cdot s \ge C N_1$.

import Mathlib
import Definitions.hex_80.hex_59.Def_OneRoundORAM

namespace OneRoundORAM

theorem amortized : ∃ C : ℝ, 0 < C ∧
    ∀ {B₁ R : Type} [Fintype B₁] [Fintype R] [Nonempty R] (N₁ N₂ m r w₂ : ℕ) (p : ℝ)
      (O : OneRound B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂),
      O.IsBallsInBins → N₁ ≤ Fintype.card B₁ → 30 * 10 ^ 6 ≤ N₁ →
      O.AmortizedOverhead p → 1 ≤ p → p < C * Real.sqrt N₁ →
      (∀ ops, O.corAdv ops < 0.001) →
      (∀ A : OblAdversary N₁ N₂ B₁, O.oblAdv A < 0.15) →
      C * N₁ ≤ p * stateSize m r B₁ := by sorry

end OneRoundORAM
