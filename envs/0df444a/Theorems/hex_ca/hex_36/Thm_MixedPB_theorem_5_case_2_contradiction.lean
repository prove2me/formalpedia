-- Prove2me | Theorems.hex_ca.hex_36.Thm_MixedPB_theorem_5_case_2_contradiction
-- name    : MixedPB.theorem_5_case_2_contradiction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:05:07.13672+00:00
-- url     : https://prove2.me/theorems/ca36bd34-aa49-5dfe-9521-b9c963500255
-- title:
--   Theorem 5, Case 2: closing contradiction (claims (2)-(4))
-- statement:
--   **Theorem 5, Case 2: the closing contradiction.**
--
--   Fix a PB instance with voters $N$, budget $B$, project costs $c(q)>0$, approval sets $A_i$, supporter sets $N_q$, and positive satisfaction values $\mu(q)>0$. Let $v(q)=|N_q|\mu(q)/c(q)$ be the project values. Let $p$ be a project, $N'$ a voter group with $N'\cap N_p\neq\emptyset$, and
--
--   $$
--   \nu(q)=\mu(q)\min\left\{\frac{c(q)}{|N'\cap N_q|\,\mu(q)},\ \frac{c(p)}{|N'\cap N_p|\,\mu(p)}\right\}.
--   $$
--
--   Let $P_0'$ be a set of projects not containing $p$, and $\pi'$ the Value-Based payments for $P_0'$ (any threshold value). The following cannot all hold.
--
--   1. Every $q\in P_0'$ has $v(q)\ge v(p)$.
--   2. $b'$ is a nonnegative MES budget profile with $\sum_i b'_i=\alpha'B$, and $\alpha'B<c(p)$.
--   3. Every voter's endowment satisfies $\pi'_i+b'_i\ge\beta'$.
--   4. $\sum_{q\in(P_0'\cup\{p\})\cap A_i}\nu(q)\le\beta'$ for every $i\in N'$.
--
--   In Case 2 of the proof of Theorem 5 ($v(p)>v^*$), $P_0'\subseteq P_0$ consists of pre-selected projects of value at least $v(p)$ with $c(P_0')+c(p)>B_{\text{MES}}$, which gives (1) and (2) with $\alpha'B=B_{\text{MES}}-c(P_0')$. Conditions (3)-(4) with $\beta'=\alpha'_vB/n$ come from claims (1)-(2) and the Strong EJR+ violation. The paper's claims (2), (3) and (4) then combine to the contradiction stated here.
--
--   **Formalization Note** Uses `PositiveSatisfaction`, `projectValue`, `valueBasedPayment`, `voterSatisfaction`, and `supporters` from the platform definitions.
-- source:
--   arXiv:2606.23320v2, Appendix, proof of Theorem 5, Case 2 (v(p) > v*), claims (2), (3), (4) and the final contradiction

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

namespace MixedPB

/-- The closing contradiction of Case 2 in the proof of Theorem 5 (claims (2)-(4)): Value-Based
payments (positive satisfaction `μ`) for a set `P₀'` of projects whose values are all at least
`v(p)`, nonnegative MES budgets `b'` summing to `α' B < c(p)`, endowments at least `β'`, and the
Strong EJR+ violation inequality at level `β'` over `P₀' ∪ {p}` for every `i` in a group `N'` with
`N' ∩ N_p ≠ ∅`, cannot coexist. -/
theorem theorem_5_case_2_contradiction {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ) (P₀' : Finset P)
    (vstar' α' β' : ℝ) (b' : Fin n → ℝ) (p : P) (hpP : p ∉ P₀')
    (N' : Finset (Fin n)) (hne : (N' ∩ supporters I p).Nonempty)
    (hval : ∀ q ∈ P₀', projectValue I μ p ≤ projectValue I μ q)
    (hb0 : ∀ i, 0 ≤ b' i) (hbsum : ∑ i, b' i = α' * I.budget)
    (hend : ∀ i, β' ≤ valueBasedPayment I μ P₀' vstar' i + b' i)
    (hp : α' * I.budget < I.cost p)
    (hviol : ∀ i ∈ N', voterSatisfaction I (fun q => μ q *
        min (I.cost q / ((N' ∩ supporters I q).card * μ q))
          (I.cost p / ((N' ∩ supporters I p).card * μ p))) i (insert p P₀') ≤ β') :
    False := by sorry

end MixedPB
