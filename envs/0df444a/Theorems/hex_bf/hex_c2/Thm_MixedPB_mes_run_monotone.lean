-- Prove2me | Theorems.hex_bf.hex_c2.Thm_MixedPB_mes_run_monotone
-- name    : MixedPB.mes_run_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:54:44.747601+00:00
-- url     : https://prove2.me/theorems/bfc2340b-38ab-545d-b254-e68d6025c119
-- title:
--   Monotonicity of budgets and chosen sets along an MES run
-- statement:
--   **Monotonicity along an MES run.**
--
--   Fix an instance with voters $N=\{1,\dots,n\}$ and projects $P$, and satisfaction weights $\mu(p)\ge 0$ for all $p\in P$. An MES state $s=(W_s,b_s)$ records the set $W_s$ of projects chosen so far and each voter's remaining budget $b_s(i)$. One MES step selects a project $p$ at its least rate $\rho$ (a project of minimum price among the purchasable ones), adds $p$ to the chosen set, and charges each supporter $i\in N_p$ the amount $\min(b_s(i),\rho\,\mu(p))$.
--
--   Let $s \to^{*} u$ be any (finite) MES run, with any tie-breaking, starting from a state with $b_s(i)\ge 0$ for all $i$. Then
--
--   1. $W_s \subseteq W_u$: the chosen set only grows;
--   2. $b_u(i)\le b_s(i)$ for every voter $i$: remaining budgets only decrease;
--   3. $b_u(i)\ge 0$ for every voter $i$: no voter's budget becomes negative.
--
--   Together with the fact that least MES rates can only increase when budgets decrease, this formalizes the standard observation used in the paper's analysis of MES (Section 2 and the proof of Theorem 1): during the run, the price of every remaining project never decreases, and voters never overspend.
--
--   **Formalization Note** Uses `MESState`, `MESRun`, and `mesNext` from `Definitions.Def_MixedPB_MES`. The hypothesis $\mu\ge0$ covers both cost satisfaction ($\mu = \mathrm{cost}$) and the positive-satisfaction setting.
-- source:
--   arXiv:2606.23320v2, Section 2 (Method of Equal Shares, definition of the run) and proof of Theorem 1

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB

/-- Along any MES run with nonnegative satisfaction weights and nonnegative initial budgets,
the chosen set only grows, every voter's remaining budget only decreases, and budgets stay
nonnegative. -/
theorem mes_run_monotone {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : ∀ p, 0 ≤ μ p) (s u : MESState n P)
    (h : MESRun I μ s u) (hb : ∀ i, 0 ≤ s.remaining i) :
    s.chosen ⊆ u.chosen ∧ (∀ i, u.remaining i ≤ s.remaining i) ∧ (∀ i, 0 ≤ u.remaining i) := by sorry

end MixedPB
