-- Prove2me | Theorems.hex_bb.hex_71.Thm_ProperEqExtensive_Sec2_perfectEq_isMixed
-- name    : ProperEqExtensive.Sec2.perfectEq_isMixed
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:04:19.153824+00:00
-- url     : https://prove2.me/theorems/bb719cdb-6883-53b0-bdde-3647fe3cb062
-- title:
--   Perfect equilibria are mixed-strategy profiles
-- statement:
--   Let $G$ be a finite normal-form game and let $\pi^\ast$ be a perfect equilibrium (Definition 2.5): a limit of $\varepsilon^{(t)}$-perfect equilibria $\pi^{(t)}$ with $\varepsilon^{(t)}>0$ and $\varepsilon^{(t)}\to0$. Then $\pi^\ast$ is a mixed-strategy profile: for every player $i$,
--
--   $$\pi^\ast_i(a)\ge0\ \ \text{for all } a\in S_i,\qquad \sum_{a\in S_i}\pi^\ast_i(a)=1 .$$
--
--   Each $\pi^{(t)}_i$ is fully mixed, and the probability simplex is closed, so the limit is a probability distribution. This well-definedness fact is needed whenever perfect (and hence proper) equilibria are compared with Nash equilibria, which are defined only on mixed profiles.
--
--   **Formalization Note** The conclusion is `NFGame.IsMixedProfile`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Definitions 2.2-2.5, p. 5 (PDF p. 7).

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem perfectEq_isMixed {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (πs : ∀ j, S j → ℝ) (h : G.IsPerfectEq πs) : NFGame.IsMixedProfile πs := by sorry

end ProperEqExtensive.Sec2
