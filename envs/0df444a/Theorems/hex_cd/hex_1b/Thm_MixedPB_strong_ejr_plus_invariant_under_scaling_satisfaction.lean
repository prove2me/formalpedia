-- Prove2me | Theorems.hex_cd.hex_1b.Thm_MixedPB_strong_ejr_plus_invariant_under_scaling_satisfaction
-- name    : MixedPB.strong_ejr_plus_invariant_under_scaling_satisfaction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:36:25.074008+00:00
-- url     : https://prove2.me/theorems/cd1bfea1-98fe-5097-a77b-629b7bdbfa69
-- title:
--   Strong EJR+ is invariant under rescaling the satisfaction function
-- statement:
--   Let $I$ be a participatory budgeting instance and let $\mu$ and $\mu'$ be positive additive, shared satisfaction functions (Section 7.2) with
--   $$
--   \mu'(p)=t\,\mu(p)\qquad\text{for all projects } p,
--   $$
--   for some constant $t>0$. Then, for every $\alpha$ and every outcome $P^*$,
--   $$
--   P^* \text{ satisfies } \alpha\text{-budget Strong EJR+ up to any project w.r.t. } \mu' \iff P^* \text{ satisfies it w.r.t. } \mu .
--   $$
--
--   Recall that $P^*$ satisfies $\alpha$-budget Strong EJR+ up to any project (Definition 11) if for every $p\notin P^*$ and every group $N'$ with $N'\cap N_p\neq\emptyset$ some voter $i\in N'$ has
--   $$
--   \sum_{p'\in (P^*\cup\{p\})\cap A_i}\mu(p')\cdot\min\Big\{\frac{c(p')}{|N'\cap N_{p'}|\,\mu(p')},\ \frac{c(p)}{|N'\cap N_p|\,\mu(p)}\Big\}>\alpha\frac{B}{n}.
--   $$
--   Each summand is unchanged when $\mu$ is multiplied by $t>0$. So the axiom, and hence every guarantee stated in terms of it (such as Theorem 5 for the Value-Based method), does not depend on the unit in which satisfaction is measured.
--
--   **Formalization Note** Satisfaction functions are `GeneralSatisfaction I` structures with positive values; the scaling is the hypothesis `∀ p, G'.μ p = t * G.μ p`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 7.2, Definition 11 (alpha-budget Strong EJR+ up to any project).

import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction

namespace MixedPB

theorem strong_ejr_plus_invariant_under_scaling_satisfaction {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (G G' : GeneralSatisfaction I) (t : ℝ) (ht : 0 < t)
    (h : ∀ p, G'.μ p = t * G.μ p) (α : ℝ) (Pstar : Finset P) :
    StrongEJRPlus I G' α Pstar ↔ StrongEJRPlus I G α Pstar := by sorry

end MixedPB
