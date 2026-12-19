-- Prove2me | Theorems.hex_87.hex_60.Thm_ProperEqExtensive_Sec2_perfectEq_exists_of_eps
-- name    : ProperEqExtensive.Sec2.perfectEq_exists_of_eps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:57:06.519258+00:00
-- url     : https://prove2.me/theorems/87607c23-10ab-5404-9e19-5f1ec9d23d44
-- title:
--   $\varepsilon$-perfect equilibria for all $\varepsilon>0$ yield a perfect equilibrium
-- statement:
--   Let $G$ be a finite normal-form game. Suppose that for every $\varepsilon>0$ the game has an $\varepsilon$-perfect equilibrium (Definition 2.5): a profile $\pi$ in which every player's strategy is an $\varepsilon$-perfect best response (Definition 2.3). That is, $\pi_i$ is fully mixed and $\pi_i(a)\le\varepsilon$ whenever some $b$ has $u_i(a,\pi_{-i})<u_i(b,\pi_{-i})$. Then $G$ has a perfect equilibrium: there are $\varepsilon^{(t)}>0$ with $\varepsilon^{(t)}\to0$ and $\varepsilon^{(t)}$-perfect equilibria $\pi^{(t)}$ with
--
--   $$\pi^{(t)}\longrightarrow\pi^\ast .$$
--
--   This is the compactness half of Selten's existence theorem for trembling-hand perfect equilibria, recalled in Section 2. Approximate $\varepsilon$-perfect equilibria exist by a fixed-point argument, and compactness of the product of simplices yields an exact limit.
--
--   **Formalization Note** The hypothesis uses `NFGame.IsEpsPerfectEq` and the conclusion `NFGame.IsPerfectEq`. Convergence is in the product topology.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Definitions 2.3 and 2.5, p. 5 (PDF p. 7); existence of perfect equilibria (Selten 1975) recalled in Section 2.

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem perfectEq_exists_of_eps {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (h : ∀ ε : ℝ, 0 < ε → ∃ π, G.IsEpsPerfectEq ε π) :
    ∃ πs, G.IsPerfectEq πs := by sorry

end ProperEqExtensive.Sec2
