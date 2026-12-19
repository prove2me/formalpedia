-- Prove2me | Theorems.hex_76.hex_97.Thm_MixedPB_ejr_plus_critical_share_attained
-- name    : MixedPB.ejr_plus_critical_share_attained
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:34:44.610484+00:00
-- url     : https://prove2.me/theorems/769763ee-21ca-59aa-a186-3b9d6f8c8928
-- title:
--   EJR+X holds iff $\alpha<\alpha_0$ (footnote 9: supremum and smallest violation)
-- statement:
--   **The EJR+ proportionality degree of an outcome: a supremum, with a smallest violating share.**
--
--   Let $I$ be a participatory-budgeting instance and $P^*\neq P$ an outcome. Then there is a number $\alpha_0>0$ such that, for every $\alpha\in\mathbb R$,
--
--   $$
--   P^*\ \text{satisfies } \alpha\text{-budget EJR+ up to any project}\iff \alpha<\alpha_0 .
--   $$
--
--   Consequently $\alpha_0$ is the supremum of the shares $\alpha$ for which $P^*$ satisfies $\alpha$-budget EJR+X. It is not attained, and it is the smallest share for which $P^*$ violates $\alpha$-budget EJR+X. Explicitly,
--
--   $$
--   \alpha_0=\min_{(N',p)}\ \max_{i\in N'}\ \frac{\big(c(A_i\cap P^*)+c(p)\big)\,n}{|N'|\,B},
--   $$
--
--   where $(N',p)$ ranges over nonempty groups and commonly approved projects $p\notin P^*$.
--
--   This is footnote 9 in Section 6: the proportionality measure "maximum value of $\alpha$ for which $P^*$ satisfies $\alpha$-budget EJR+X" is "technically a supremum; we look for the smallest value of $\alpha$ for which $P^*$ violates $\alpha$-budget EJR+X." The theorem shows that this smallest violating value exists and equals the supremum.
--
--   **Formalization Note** The hypothesis $P^*\neq P$ ensures that some admissible pair exists: a singleton group of a supporter of an unselected project. If $P^*=P$, EJR+X holds vacuously for every $\alpha$.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, Section 6 (Measures), PDF p. 13, and footnote 9: "This is technically a supremum; we look for the smallest value of alpha for which P* violates alpha-budget EJR+X."

import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus

set_option autoImplicit false

namespace MixedPB

theorem ejr_plus_critical_share_attained {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (Pstar : Finset P) (hP : ∃ p, p ∉ Pstar) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, EJRPlus I α Pstar ↔ α < α₀ := by sorry

end MixedPB
