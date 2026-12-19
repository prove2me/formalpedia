-- Prove2me | Theorems.hex_5c.hex_72.Thm_MixedPB_theorem_5_case_1
-- name    : MixedPB.theorem_5_case_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:07:42.485464+00:00
-- url     : https://prove2.me/theorems/5c725806-b585-5fe5-baf4-9f8d6fc9ab0d
-- title:
--   Theorem 5, Case 1: no Strong EJR+ violation by projects with v(p) <= v*
-- statement:
--   **Theorem 5, Case 1: no Strong EJR+ violation by a project with $v(p)\le v^*$.**
--
--   Fix a PB instance with voters $N=\{1,\dots,n\}$, project costs $c(q)>0$, approval sets $A_i$, supporter sets $N_q$, and positive satisfaction values $\mu(q)>0$. Let $v(q)=|N_q|\mu(q)/c(q)$ be the project values. Let $(\pi_i)$ be the Value-Based payments for the pre-selected set $P_0$ with threshold value $v^*$, and let $(b_i)$ be nonnegative MES budgets with endowments
--
--   $$
--   \pi_i+b_i\ \ge\ \beta\qquad(i\in N);
--   $$
--
--   in the paper, $\beta=\alpha_{\text{Value-Based}}B/n$. Run MES from $P_0$ with budgets $b$ until termination, with outcome $P^*$.
--
--   Then there is no project $p\notin P^*$ with $v(p)\le v^*$ and voter group $N'$ with $N'\cap N_p\neq\emptyset$ such that, for every $i\in N'$,
--
--   $$
--   \sum_{q\in(P^*\cup\{p\})\cap A_i}\mu(q)\min\left\{\frac{c(q)}{|N'\cap N_q|\,\mu(q)},\ \frac{c(p)}{|N'\cap N_p|\,\mu(p)}\right\}\ \le\ \beta .
--   $$
--
--   This is Case 1 of the proof of Theorem 5 (MES with Value-Based pre-allocation satisfies $\alpha_{\text{Value-Based}}$-budget Strong EJR+ up to any project).
--
--   **Formalization Note** Uses `IsValueBasedPayment`, `projectValue`, `MESRun`, `MESTerminal`, `voterSatisfaction`, and `supporters` from the platform definitions.
-- source:
--   arXiv:2606.23320v2, Appendix, proof of Theorem 5, Case 1 (v(p) <= v*)

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

namespace MixedPB

/-- Theorem 5, Case 1 (`v(p) ≤ v*`): after Value-Based pre-allocation with positive satisfaction
`μ`, if every voter's endowment `π_i + b_i` is at least `β` and MES runs to termination from the
budgets `b`, then no project `p` outside the outcome `P*` with `v(p) ≤ v*` and no voter group
`N'` with `N' ∩ N_p ≠ ∅` witness a Strong EJR+ violation at level `β`, i.e. it is impossible that
`∑_{q ∈ (P* ∪ {p}) ∩ A_i} μ(q) min{c(q)/(|N' ∩ N_q| μ(q)), c(p)/(|N' ∩ N_p| μ(p))} ≤ β` for all
`i ∈ N'`. -/
theorem theorem_5_case_1 {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (B_MES : ℝ) (P₀ : Finset P) (π b : Fin n → ℝ)
    (vstar β : ℝ) (hVB : IsValueBasedPayment I μ B_MES P₀ π vstar)
    (hb0 : ∀ i, 0 ≤ b i) (hend : ∀ i, β ≤ π i + b i)
    (u : MESState n P) (hrun : MESRun I μ ⟨P₀, b⟩ u) (hterm : MESTerminal I u)
    (p : P) (hp : p ∉ u.chosen) (hcase : projectValue I μ p ≤ vstar)
    (N' : Finset (Fin n)) (hne : (N' ∩ supporters I p).Nonempty)
    (hviol : ∀ i ∈ N', voterSatisfaction I (fun q => μ q *
        min (I.cost q / ((N' ∩ supporters I q).card * μ q))
          (I.cost p / ((N' ∩ supporters I p).card * μ p))) i (insert p u.chosen) ≤ β) :
    False := by sorry

end MixedPB
