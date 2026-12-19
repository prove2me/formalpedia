-- Prove2me | Theorems.hex_4a.hex_83.Thm_MixedPB_strong_ejr_plus_cost_satisfaction_form
-- name    : MixedPB.strong_ejr_plus_cost_satisfaction_form
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:16:17.564461+00:00
-- url     : https://prove2.me/theorems/4a831d54-e397-5af9-b065-a019fea2e060
-- title:
--   Strong EJR+ up to any project for cost satisfaction
-- statement:
--   **Strong EJR+ up to any project under cost satisfaction.**
--
--   Let $I$ be a participatory-budgeting instance with budget $B$, $n$ voters and positive costs, and take the satisfaction function to be the cost, $\mu(q)=c(q)$. For a group $N'$ and a project $q$ write $N'_q=N'\cap N_q$. Then an outcome $P^*$ satisfies $\alpha$-budget Strong EJR+ up to any project (Definition 11) if and only if, for every $p\in P\setminus P^*$ and every group $N'$ with $N'_p\neq\emptyset$, there is a voter $i\in N'$ with
--
--   $$
--   \sum_{p'\in(P^*\cup\{p\})\cap A_i}\min\Big\{\frac{c(p')}{|N'_{p'}|},\ \frac{c(p')}{|N'_p|}\Big\}>\alpha\frac{B}{n}.
--   $$
--
--   This is the displayed reduction in Section 7.2 ("For cost satisfaction this condition reduces to ..."). It identifies Definition 11 with the cost-satisfaction strengthening of $\alpha$-budget EJR+ up to any project.
--
--   **Formalization Note** The identity holds term by term: $c(p')\cdot\min\{c(p')/(|N'_{p'}|c(p')),\ c(p)/(|N'_p|c(p))\}=\min\{c(p')/|N'_{p'}|,\ c(p')/|N'_p|\}$, which in Lean is valid even when a denominator is $0$ (division by zero is $0$).
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, Section 7.2, Definition 11 and the following display: "For cost satisfaction this condition reduces to sum_{p in (P* u {p}) n A_i} min{c(p)/|N n N_p|, c(p)/|N n N_p|} > alpha B/n" (PDF pp. 17-18).

import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction

set_option autoImplicit false

namespace MixedPB

theorem strong_ejr_plus_cost_satisfaction_form {n : ℕ} {P : Type*} [Fintype P]
    [DecidableEq P] (I : Instance n P) (G : GeneralSatisfaction I) (hG : G.μ = I.cost)
    (α : ℝ) (Pstar : Finset P) :
    StrongEJRPlus I G α Pstar ↔
      ∀ p ∉ Pstar, ∀ N' : Finset (Fin n), (N' ∩ supporters I p).Nonempty →
        ∃ i ∈ N', α * I.budget / (n : ℝ) <
          ∑ q ∈ (insert p Pstar) ∩ I.approvals i,
            min (I.cost q / ((N' ∩ supporters I q).card : ℝ))
              (I.cost q / ((N' ∩ supporters I p).card : ℝ)) := by sorry

end MixedPB
