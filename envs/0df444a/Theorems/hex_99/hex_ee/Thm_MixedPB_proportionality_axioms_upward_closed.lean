-- Prove2me | Theorems.hex_99.hex_ee.Thm_MixedPB_proportionality_axioms_upward_closed
-- name    : MixedPB.proportionality_axioms_upward_closed
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:06:16.034959+00:00
-- url     : https://prove2.me/theorems/99ee14a6-8451-54d8-9c5b-f81f1ce842e2
-- title:
--   All EJR-type axioms are upward closed (monotone)
-- statement:
--   **The proportionality axioms of the paper are preserved under adding projects.**
--
--   Let $I$ be a participatory-budgeting instance, $\alpha$ a budget share, and $P^*\subseteq Q$ two outcomes. If $P^*$ satisfies one of the following axioms, then so does $Q$:
--
--   1. $\alpha$-budget EJR+ up to any project (Definition 3);
--   2. $\alpha$-budget EJR+ up to any $k$ projects, for every $k$ (Definition 8);
--   3. $\alpha$-budget Strong EJR+ up to any project, for every positive additive satisfaction function (Definition 11);
--   4. $\alpha$-budget EJR (Definition 13);
--   5. $\alpha$-budget EJR up to one project (Definition 14);
--   6. $\alpha$-budget EJR up to $k$ projects, for every $k$ (Definition 15).
--
--   In the terminology of Definition 6, each of these properties is monotone. This justifies the step in Section 5: "Any proportionality guarantee that we can prove for $P^*$ directly translates to the same guarantee for the outcome of any mixed rule $\mathcal R$ with $R_k=\mathrm{MES}_M$ … This is because $P^*$ will be contained in the output of $\mathcal R$."
--
--   **Formalization Note** For EJR1 and EJR$k$ the witness projects may themselves be added to $Q$. In that case their cost is already counted in the satisfaction under $Q$, and a project of $T\setminus Q$ (respectively the remaining witnesses) serves as the new witness.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, Section 5, PDF p. 10 ("Any proportionality guarantee that we can prove for P* directly translates to the same guarantee for the outcome of any mixed rule R with R_k = MES_M ... because P* will be contained in the output of R"); Definitions 3, 6, 8, 11, 13-15.

import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction

set_option autoImplicit false

namespace MixedPB

theorem proportionality_axioms_upward_closed {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (Pstar Q : Finset P) (hPQ : Pstar ⊆ Q) :
    (EJRPlus I α Pstar → EJRPlus I α Q) ∧
    (∀ k : ℕ, EJRPlusK I α k Pstar → EJRPlusK I α k Q) ∧
    (∀ G : GeneralSatisfaction I, StrongEJRPlus I G α Pstar → StrongEJRPlus I G α Q) ∧
    (EJR I α Pstar → EJR I α Q) ∧
    (EJR1 I α Pstar → EJR1 I α Q) ∧
    (∀ k : ℕ, EJRk I α k Pstar → EJRk I α k Q) := by sorry

end MixedPB
