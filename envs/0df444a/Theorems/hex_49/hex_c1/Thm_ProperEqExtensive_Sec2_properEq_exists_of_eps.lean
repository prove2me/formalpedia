-- Prove2me | Theorems.hex_49.hex_c1.Thm_ProperEqExtensive_Sec2_properEq_exists_of_eps
-- name    : ProperEqExtensive.Sec2.properEq_exists_of_eps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:40:26.217891+00:00
-- url     : https://prove2.me/theorems/49c12e6b-e900-5205-9f95-381a453e9066
-- title:
--   $\varepsilon$-proper equilibria for all $\varepsilon>0$ yield a proper equilibrium
-- statement:
--   Let $G$ be a finite normal-form game. Suppose that for every $\varepsilon>0$ the game has an $\varepsilon$-proper equilibrium (Definition 2.5): a fully mixed profile $\pi$ in which every player's strategy is an $\varepsilon$-proper best response, i.e. $u_i(a,\pi_{-i})<u_i(b,\pi_{-i})$ implies $\pi_i(a)\le\varepsilon\,\pi_i(b)$. Then $G$ has a proper equilibrium: there are $\varepsilon^{(t)}>0$ with $\varepsilon^{(t)}\to0$ and $\varepsilon^{(t)}$-proper equilibria $\pi^{(t)}$ with
--
--   $$\pi^{(t)}\longrightarrow\pi^\ast .$$
--
--   This is the compactness half of Myerson's existence theorem for proper equilibria, which the paper recalls in Section 2. The other half, existence of $\varepsilon$-proper equilibria for every $\varepsilon>0$, comes from a fixed-point argument. Compactness then turns those approximate equilibria into an exact proper equilibrium.
--
--   **Formalization Note** The hypothesis uses `NFGame.IsEpsProperEq` and the conclusion `NFGame.IsProperEq`. Convergence is coordinatewise in the product topology.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Definition 2.5, p. 5 (PDF p. 7), and the existence of proper equilibria (Myerson 1978) recalled in Section 2.

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem properEq_exists_of_eps {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (h : ∀ ε : ℝ, 0 < ε → ∃ π, G.IsEpsProperEq ε π) :
    ∃ πs, G.IsProperEq πs := by sorry

end ProperEqExtensive.Sec2
