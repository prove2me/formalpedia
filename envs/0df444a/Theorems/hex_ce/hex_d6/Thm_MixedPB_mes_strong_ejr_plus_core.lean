-- Prove2me | Theorems.hex_ce.hex_d6.Thm_MixedPB_mes_strong_ejr_plus_core
-- name    : MixedPB.mes_strong_ejr_plus_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:59:32.854128+00:00
-- url     : https://prove2.me/theorems/ced6b50f-0776-5ca6-a615-d91e06dff7cb
-- title:
--   Strong EJR+ core of MES (following Skowron)
-- statement:
--   **The Strong EJR+ core of the Method of Equal Shares.**
--
--   Fix a PB instance with voters $N$, project costs $c(q)>0$, approval sets $A_i$, supporter sets $N_q$, and positive satisfaction values $\mu(q)>0$. Run MES (with arbitrary tie-breaking) from the pre-selected set $P_0$ and nonnegative initial MES budgets $(b_i)_{i\in N}$ until termination, with outcome $P^*\supseteq P_0$.
--
--   Let $p\notin P^*$ and let $N'\subseteq N$ be a voter group with $N'\cap N_p\neq\emptyset$. For every project $q$ put
--
--   $$
--   m(q)=\min\left\{\frac{c(q)}{|N'\cap N_q|\,\mu(q)},\ \frac{c(p)}{|N'\cap N_p|\,\mu(p)}\right\}.
--   $$
--
--   Then it is **impossible** that every voter $i\in N'$ satisfies
--
--   $$
--   \sum_{q\in((P^*\setminus P_0)\cup\{p\})\cap A_i}\mu(q)\,m(q)\ \le\ b_i .
--   $$
--
--   This is the MES part of Case 1 in the proof of Theorem 5 (Value-Based MES satisfies $\alpha_{\text{Value-Based}}$-budget Strong EJR+ up to any project), following Skowron.
--
--   1. No voter in $N'$ ever pays more than $\mu(q)m(q)$ for a selected project $q$.
--   2. Therefore the voters in $N'\cap N_p$ retain enough to buy $p$ at termination.
--
--   The pre-allocated projects $P_0$ are excluded from the sum. Their contribution is handled by the pre-allocation bound [value_based_charge_le_strong_ejr_bound](p2m:theorem/259554e0-8579-5081-920d-cef345fdeb70) together with the endowment condition $\pi_i+b_i\ge\alpha_vB/n$.
--
--   **Formalization Note** Uses `MESRun`, `MESTerminal`, `PositiveSatisfaction`, `voterSatisfaction` (with weights $q\mapsto\mu(q)m(q)$), and `supporters` from `Definitions.Def_MixedPB_MES`. When $N'\cap N_q=\emptyset$, Lean's convention $x/0=0$ gives $m(q)=0$, so such projects contribute nothing.
-- source:
--   arXiv:2606.23320v2, Appendix, proof of Theorem 5, Case 1 (MES part, following Skowron [2026]) and the concluding remaining-funds argument

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB

/-- Strong EJR+ core of MES (proof of Theorem 5, Case 1, following Skowron): consider a terminal
run of MES with positive satisfaction `μ` from `(P₀, b)`, `b ≥ 0`. For `p` outside the outcome
`P*` and a voter group `N'` with `N' ∩ N_p ≠ ∅`, let
`m(q) = min{c(q) / (|N' ∩ N_q| μ(q)), c(p) / (|N' ∩ N_p| μ(p))}`. Then it is impossible that
every `i ∈ N'` has `∑_{q ∈ ((P* \ P₀) ∪ {p}) ∩ A_i} μ(q) m(q) ≤ b_i`. -/
theorem mes_strong_ejr_plus_core {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ) (P₀ : Finset P)
    (b : Fin n → ℝ) (hb0 : ∀ i, 0 ≤ b i)
    (u : MESState n P) (hrun : MESRun I μ ⟨P₀, b⟩ u) (hterm : MESTerminal I u)
    (p : P) (hp : p ∉ u.chosen) (N' : Finset (Fin n)) (hne : (N' ∩ supporters I p).Nonempty)
    (hviol : ∀ i ∈ N', voterSatisfaction I (fun q => μ q *
        min (I.cost q / ((N' ∩ supporters I q).card * μ q))
          (I.cost p / ((N' ∩ supporters I p).card * μ p))) i (insert p (u.chosen \ P₀)) ≤ b i) :
    False := by sorry

end MixedPB
