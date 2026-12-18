-- Prove2me | Theorems.hex_68.hex_8f.Thm_MixedPB_rebalanced_unique
-- name    : MixedPB.rebalanced_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:01:18.073953+00:00
-- url     : https://prove2.me/theorems/688f5f58-8bb1-5ea2-943c-9b1291bd41ed
-- title:
--   The rebalanced voter-budget profile is unique
-- statement:
--   **The rebalanced voter-budget profile is unique.**
--
--   Fix a payment profile $\pi\in\mathbb R^n$ and a share $\alpha$. Suppose $b$ and $b'$ are both rebalanced for $(\pi,\alpha)$. That is, each is a nonnegative profile of total $\alpha B$ that maximizes the minimum endowment $\min_i(\pi_i+b_i)$. Then
--   $$b=b'.$$
--   Explicitly, $b_i=\max\{L-\pi_i,0\}$, where $L$ is the optimal minimum endowment.
--
--   Together with existence (`MixedPB.exists_rebalanced`), this shows that a pre-allocation method determines a single voter-budget profile from its payments. The paper relies on this when it speaks of *the* voter budget profile produced by Equal-Split, MES-Style or Value-Based, for example in Proposition 10.
-- source:
--   arXiv:2606.23320v2, Definition 7 (rebalancing step) and Proposition 10 (the Value-Based voter budget profile)

import Definitions.hex_c0.hex_5b.Def_MixedPB_Preallocation

set_option autoImplicit false

namespace MixedPB

/-- The rebalanced voter-budget profile is unique: two budget profiles that both rebalance the
same payment profile `π` at the same share `α` coincide. -/
theorem rebalanced_unique {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (π b b' : Fin n → ℝ)
    (h : IsRebalanced I α π b) (h' : IsRebalanced I α π b') : b = b' := by sorry

end MixedPB
