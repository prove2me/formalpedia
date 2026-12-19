-- Prove2me | Theorems.hex_4c.hex_90.Thm_MixedPB_mixed_stage_nested
-- name    : MixedPB.mixed_stage_nested
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:13:07.422784+00:00
-- url     : https://prove2.me/theorems/4c904717-ac74-51b4-855d-1392b7900282
-- title:
--   Mixed rules: $P_0\subseteq P_{k-1}\subseteq P_k\subseteq P^*$ and stage feasibility
-- statement:
--   **Each stage of a mixed rule sits inside the final outcome.**
--
--   Let $\mathcal R=[R_1,\dots,R_m]$ be a mixed voting rule (Definition 4) whose constituents are voting rules (Definition 1), with nondecreasing rule budgets $B_1\le\dots\le B_m\le B$ and pre-selected set $P_0$ with $c(P_0)\le B_1$. Execute $\mathcal R$ on an instance $I$, producing $P_k=R_k(I,B_k,P_{k-1})$ and final outcome $P^*=P_m$. Then, for every stage $k$,
--
--   $$
--   P_0\subseteq P_{k-1}\subseteq P_k\subseteq P^*,\qquad c(P_{k-1})\le B_k,\qquad c(P_k)\le B_k .
--   $$
--
--   In particular the available budget share $\alpha_k=(B_k-c(P_{k-1}))/B$ of every stage is nonnegative. Any outcome property that is preserved under adding projects therefore transfers from the stage outcome $P_k$ to the final outcome $P^*$.
--
--   This is the fact used throughout Section 5: "Any proportionality guarantee that we can prove for $P^*=\mathrm{MES}_M(B_{\mathrm{MES}},P_0)$ directly translates to the same guarantee for the outcome of any mixed rule $\mathcal R$ with $R_k=\mathrm{MES}_M$ … This is because $P^*$ will be contained in the output of $\mathcal R$", and "$P^*$ will be contained in the outcome of $\mathcal R$" in the proof of Theorem 1.
--
--   **Formalization Note** A stage is given by `HasStage`, which splits the rule list as $rs_1\mathbin{+\!\!+}R::rs_2$ together with the runs before and after it.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, Definitions 1, 4, 5 (Section 2) and Section 5, PDF p. 10 ("because P* will be contained in the output of R"); proof of Theorem 1 ("as P* will be contained in the outcome of R").

import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

namespace MixedPB

theorem mixed_stage_nested {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ)
    (P₀ Pstar : Finset P) (R : VotingRule n P) (B : ℝ) (pre post : Finset P)
    (h : IsMixedExecution I rules budgets P₀ Pstar)
    (hs : HasStage I rules budgets P₀ Pstar R B pre post) :
    P₀ ⊆ pre ∧ pre ⊆ post ∧ post ⊆ Pstar ∧ costSet I pre ≤ B ∧ costSet I post ≤ B := by sorry

end MixedPB
