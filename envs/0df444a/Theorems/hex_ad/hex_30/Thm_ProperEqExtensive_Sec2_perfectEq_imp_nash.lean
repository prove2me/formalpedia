-- Prove2me | Theorems.hex_ad.hex_30.Thm_ProperEqExtensive_Sec2_perfectEq_imp_nash
-- name    : ProperEqExtensive.Sec2.perfectEq_imp_nash
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:05:57.882663+00:00
-- url     : https://prove2.me/theorems/ad30b4fb-0794-56cc-825f-5284c9349153
-- title:
--   Every perfect equilibrium is a Nash equilibrium
-- statement:
--   Let $G$ be a finite normal-form game with player set $\iota$, finite pure-strategy sets $S_i$ and utilities $u_i$. Every perfect equilibrium of $G$ is a Nash equilibrium:
--
--   $$\pi^\ast=\lim_{t\to\infty}\pi^{(t)},\quad \varepsilon^{(t)}\downarrow 0,\quad \pi^{(t)}\ \varepsilon^{(t)}\text{-perfect}\;\Longrightarrow\;\pi^\ast\ \text{is a mixed profile and}\ u_i(a,\pi^\ast_{-i})\le u_i(\pi^\ast)\ \ \forall i,\ \forall a\in S_i.$$
--
--   Here an $\varepsilon$-perfect equilibrium (Definitions 2.3 and 2.5 of the paper) is a fully mixed profile in which every strictly suboptimal pure strategy is played with probability at most $\varepsilon$. A Nash equilibrium (Definition 2.2) is a mixed profile in which no player gains by deviating to a pure strategy.
--
--   Together with the fact that proper equilibria are perfect, this gives the refinement hierarchy Nash $\supseteq$ perfect $\supseteq$ proper on which the paper's notions of perfect and proper equilibria are built (Section 2).
--
--   **Formalization Note** The notions are `NFGame.IsPerfectEq` and `NFGame.IsNash` from `Def_ProperEqExtensive_Game`. The limit is taken in the product topology on profiles $\prod_i \mathbb R^{S_i}$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2, p. 4 (PDF p. 7): Definitions 2.2, 2.3, 2.5 (perfect equilibrium as a limit of ε-perfect equilibria refining Nash equilibrium).

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec2

open ProperEqExtensive NFGame

theorem perfectEq_imp_nash {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (πs : ∀ j, S j → ℝ) (h : G.IsPerfectEq πs) : G.IsNash πs := by sorry

end ProperEqExtensive.Sec2
