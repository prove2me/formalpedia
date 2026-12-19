-- Prove2me | Theorems.hex_8e.hex_2a.Thm_MixedPB_mes_run_split_at_first_over_cap
-- name    : MixedPB.mes_run_split_at_first_over_cap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:45:33.459026+00:00
-- url     : https://prove2.me/theorems/8e2ab6c8-daf4-5e93-9063-b38e618c3800
-- title:
--   Splitting an MES run through the first selection above a price cap
-- statement:
--   **Splitting an MES run at the first selection above a per-project price cap.**
--
--   Fix an instance with voters $N$, approval sets $A_i$, supporter sets $N_q$, and nonnegative satisfaction weights $\mu\ge0$. Fix a voter group $N'\subseteq N$ and a price cap $m(q)$ for every project. Write
--
--   $$
--   U_i(S)=\sum_{q\in S\cap A_i}\mu(q)\,m(q)
--   $$
--
--   for voter $i$'s cap-weighted satisfaction with a set $S$. Let $s\to^{*}u$ be any MES run with arbitrary tie-breaking, where states $s=(W_s,b_s)$ consist of the chosen set and the remaining budgets. Then one of the following holds.
--
--   1. Every voter $i\in N'$ spends at most her cap-weighted gain over the whole run: $b_s(i)-b_u(i)\le U_i(W_u)-U_i(W_s)$.
--   2. The run passes through a state $t$ at which MES selects a project $q$ with $N'\cap N_q\neq\emptyset$ at a price $\rho>m(q)$, and the run continues from the resulting state $\mathrm{next}(t,q,\rho)$ to $u$ (so $q$ is in the final outcome); and up to $t$ every voter $i\in N'$ spent at most her cap-weighted gain: $b_s(i)-b_t(i)\le U_i(W_t)-U_i(W_s)$.
--
--   This is the "consider the first time a voter $i\in N'$ would pay more than this value" step in the proof of Theorem 5 (Strong EJR+), following Skowron. There the cap is
--   $$m(q)=\min\left\{\frac{c(q)}{|N'\cap N_q|\mu(q)},\frac{c(p)}{|N'\cap N_p|\mu(p)}\right\}.$$
--
--   **Formalization Note** This sharpens [mes_run_split_first_over_cap](p2m:theorem/be77f90f-c14f-5ec3-bc0e-6ea7a8dce60c) by recording that the run continues through the over-cap selection. Uses `mesNext`, `MESRun`, `MESSelects`, `voterSatisfaction` (with weights $q\mapsto\mu(q)m(q)$), and `supporters` from `Definitions.Def_MixedPB_MES`.
-- source:
--   arXiv:2606.23320v2, Appendix, proof of Theorem 5, Case 1 (consider the first time a voter i in N' would pay more than this value; following Skowron)

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB

/-- Splitting an MES run at the first selection exceeding a per-project price cap (proof of
Theorem 5): given a voter group `N'` and caps `m : P → ℝ`, either every voter in `N'` spends,
over the whole run, at most her cap-weighted satisfaction gain `∑ μ(q) m(q)`, or the run passes
through a state `t` at which a project `q` with `N' ∩ N_q ≠ ∅` is selected at a
price `ρ > m(q)` and the run continues from the resulting state `mesNext t q ρ` to `u`, and up to `t` every voter in `N'` spent at most her cap-weighted gain. -/
theorem mes_run_split_at_first_over_cap {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : ∀ q, 0 ≤ μ q) (N' : Finset (Fin n)) (m : P → ℝ)
    (s u : MESState n P) (h : MESRun I μ s u) :
    (∀ i ∈ N', s.remaining i - u.remaining i ≤
        voterSatisfaction I (fun q => μ q * m q) i u.chosen -
          voterSatisfaction I (fun q => μ q * m q) i s.chosen) ∨
    ∃ (t : MESState n P) (q : P) (ρ : ℝ), MESRun I μ s t ∧ MESRun I μ (mesNext I μ t q ρ) u ∧
      MESSelects I μ t q ρ ∧ (N' ∩ supporters I q).Nonempty ∧ m q < ρ ∧
      ∀ i ∈ N', s.remaining i - t.remaining i ≤
        voterSatisfaction I (fun q => μ q * m q) i t.chosen -
          voterSatisfaction I (fun q => μ q * m q) i s.chosen := by sorry

end MixedPB
