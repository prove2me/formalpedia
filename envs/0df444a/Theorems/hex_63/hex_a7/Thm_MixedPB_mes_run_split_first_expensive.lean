-- Prove2me | Theorems.hex_63.hex_a7.Thm_MixedPB_mes_run_split_first_expensive
-- name    : MixedPB.mes_run_split_first_expensive
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:14:21.207737+00:00
-- url     : https://prove2.me/theorems/63a70d4d-8142-5baa-982b-55c06c00103b
-- title:
--   Splitting an MES run at its first expensive selection
-- statement:
--   **Splitting an MES run at its first expensive selection.**
--
--   Fix an instance with voters $N=\{1,\dots,n\}$, approval sets $A_i$, and nonnegative satisfaction weights $\mu\ge0$. Write $u_i(S)=\sum_{q\in S\cap A_i}\mu(q)$ for voter $i$'s satisfaction with a set $S$. An MES state $s=(W_s,b_s)$ consists of the chosen set and the remaining budgets.
--
--   Let $s\to^{*}u$ be any MES run (with arbitrary tie-breaking) and $\tau\in\mathbb R$ a price threshold. Then one of the following holds.
--
--   1. Over the whole run, every voter $i$ spends at most $\tau$ per unit of satisfaction gained:
--   $$b_s(i)-b_u(i)\le\tau\,\bigl(u_i(W_u)-u_i(W_s)\bigr).$$
--   2. The run passes through a state $t$ (with $s\to^{*}t\to^{*}u$) at which MES selects a project $p$ at price $\rho>\tau$, and up to $t$ every voter $i$ spent at most $\tau$ per unit of satisfaction:
--   $$b_s(i)-b_t(i)\le\tau\,\bigl(u_i(W_t)-u_i(W_s)\bigr).$$
--
--   This is the argument of the proof of Theorem 1: some voter in $N'$ paid more than $1/|N'|$ per unit of satisfaction, so some project with $\rho(p')>1/|N'|$ was selected. *Just before the first such project was selected*, each voter had spent at most $1/|N'|$ per unit of satisfaction. The same decomposition is reused in the proofs of Theorems 2, 3 and 5.
--
--   **Formalization Note** Uses `MESRun`, `MESSelects`, and `voterSatisfaction` from `Definitions.Def_MixedPB_MES`. The intermediate state $t$ splits the run as $s\to^{*}t\to^{*}u$; this strengthens [mes_run_spending_le_or_first_expensive](p2m:theorem/33dded72-eb83-54ba-93d8-9cb43e531bb2), which only records the prefix.
-- source:
--   arXiv:2606.23320v2, Section 4, proof of Theorem 1 (at least one project with rho(p') > 1/|N'| was selected; just before the first such project ...); reused in Theorems 2, 3, 5

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB

/-- Splitting an MES run at its first expensive selection (proof of Theorem 1): for any
threshold `τ`, either every voter spends at most `τ` per unit of satisfaction over the whole run
`s →* u`, or the run passes through a state `t` (`s →* t →* u`) at which a project of price
`ρ > τ` is selected, and up to `t` every voter spent at most `τ` per unit of satisfaction. -/
theorem mes_run_split_first_expensive {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : ∀ q, 0 ≤ μ q) (τ : ℝ)
    (s u : MESState n P) (h : MESRun I μ s u) :
    (∀ i, s.remaining i - u.remaining i ≤
        τ * (voterSatisfaction I μ i u.chosen - voterSatisfaction I μ i s.chosen)) ∨
    ∃ (t : MESState n P) (p : P) (ρ : ℝ), MESRun I μ s t ∧ MESRun I μ t u ∧
      MESSelects I μ t p ρ ∧ τ < ρ ∧
      ∀ i, s.remaining i - t.remaining i ≤
        τ * (voterSatisfaction I μ i t.chosen - voterSatisfaction I μ i s.chosen) := by sorry

end MixedPB
