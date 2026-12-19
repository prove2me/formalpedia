-- Prove2me | Theorems.hex_93.hex_93.Thm_MixedPB_figure_7_ejr_variant_implications
-- name    : MixedPB.figure_7_ejr_variant_implications
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:33:22.117803+00:00
-- url     : https://prove2.me/theorems/93931c15-f58f-517c-9023-f736cc585c4d
-- title:
--   Figure 7: implications among EJR, EJR1 and EJR$k$
-- statement:
--   **The EJR-type implications of Figure 7.**
--
--   Let $I$ be a participatory-budgeting instance with $n$ voters, budget $B>0$ and positive project costs, let $P^*$ be an outcome, and let $\alpha\in\mathbb R$. A nonempty voter group $N'$ is $\alpha$-budget $T$-cohesive if every member approves every project in $T$ and $c(T)\le \alpha|N'|B/n$. Write $\alpha$-EJR, $\alpha$-EJR1 and $\alpha$-EJR$k$ for $\alpha$-budget EJR (Definition 13), EJR up to one project (Definition 14) and EJR up to $k$ projects (Definition 15), all with respect to $\alpha$-budget cohesive groups. Then:
--
--   1. $\alpha$-EJR1 holds if and only if $\alpha$-EJR$1$ (the case $k=1$ of Definition 15) holds;
--   2. for every $k\in\mathbb N$, $\alpha$-EJR$k$ implies $\alpha$-EJR$(k+1)$;
--   3. for every $k\ge 1$, $\alpha$-EJR implies $\alpha$-EJR$k$;
--   4. if $\alpha'\le\alpha$, then $\alpha$-EJR implies $\alpha'$-EJR, $\alpha$-EJR1 implies $\alpha'$-EJR1, and $\alpha$-EJR$k$ implies $\alpha'$-EJR$k$ for every $k$.
--
--   These are the arrows among the EJR-based nodes of Figure 7 of the paper: EJR $\Rightarrow\cdots\Rightarrow$ EJR2 $\Rightarrow$ EJR1 read as "EJR$k$ is weaker as $k$ grows", the remark after Definition 15 that EJR$k$ reduces to EJR1 when $k=1$, and the vertical arrows from the unrestricted to the $\alpha$-budget notions for $\alpha\le 1$.
--
--   **Formalization Note** The comparison $|T\cap P^*|>|T|-k$ in EJR$k$ is evaluated in $\mathbb Z$, as in the platform definition `EJRk`.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, Appendix (EJR variants): Definitions 13-15, the remark "EJRk reduces to EJR1 when k = 1" and Fig. 7 (relationships between PB proportionality notions, for alpha <= 1).

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants

set_option autoImplicit false

namespace MixedPB

theorem figure_7_ejr_variant_implications {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (Pstar : Finset P) :
    (EJR1 I α Pstar ↔ EJRk I α 1 Pstar) ∧
    (∀ k : ℕ, EJRk I α k Pstar → EJRk I α (k + 1) Pstar) ∧
    (∀ k : ℕ, 1 ≤ k → EJR I α Pstar → EJRk I α k Pstar) ∧
    (∀ α' : ℝ, α' ≤ α →
      (EJR I α Pstar → EJR I α' Pstar) ∧ (EJR1 I α Pstar → EJR1 I α' Pstar) ∧
      ∀ k : ℕ, EJRk I α k Pstar → EJRk I α' k Pstar) := by sorry

end MixedPB
