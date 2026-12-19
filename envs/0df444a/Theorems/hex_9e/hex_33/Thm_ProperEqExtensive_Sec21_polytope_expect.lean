-- Prove2me | Theorems.hex_9e.hex_33.Thm_ProperEqExtensive_Sec21_polytope_expect
-- name    : ProperEqExtensive.Sec21.polytope_expect
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:14:18.137122+00:00
-- url     : https://prove2.me/theorems/9e333d69-b900-525b-97ad-5484da7d39a4
-- title:
--   Polytope games: utilities and Nash equilibria depend only on expected points
-- statement:
--   In a polytope game, expected utilities depend only on the expected strategies, and so does the Nash condition.
--
--   Let $\Gamma$ be a polytope game: each player $i$ has a nonempty finite vertex set $V_i\subset\mathbb R^{d_i}$ (the pure strategies), equal to the set of extreme points of $X_i=\operatorname{conv}V_i$, and each utility $u_i:\prod_j X_j\to\mathbb R$ is multilinear, i.e. affine along segments in each player's block when the others stay in their polytopes. Let $\lambda=(\lambda_1,\dots,\lambda_n)$ be a mixed profile, $\lambda_j\in\Delta(V_j)$, with expectations $\bar x_j=\mathbb E_{s\sim\lambda_j}s\in X_j$. Then:
--
--   1. for every player $i$,
--   $$
--   \mathbb E_{s\sim\lambda}\,u_i(s)=u_i(\bar x_1,\dots,\bar x_n);
--   $$
--   2. $\lambda$ is a Nash equilibrium if and only if, for every player $i$ and every pure strategy $s_i\in V_i$,
--   $$
--   u_i(s_i,\bar x_{-i})\le u_i(\bar x).
--   $$
--
--   This is the observation of Section 2.1 of the source: "for polytope games, by multilinearity of the utility, it is easy to see that the utilities of each player depend only on the expectations: for example, whether $\lambda_i$ is a Nash equilibrium depends only on the point $\mathbb E_{s\sim\lambda}s\in X$." It justifies representing strategies of polytope games by points of $X$ rather than by distributions over the exponentially many vertices.
--
--   **Formalization Note** Polytope games are `VGame` with `IsPolytopeGame` from the platform definition `ProperEqExtensive_Game`; the represented normal-form game is `toNF`, its expected utility `expUtil`, and `expect` is the profile of expected points. The extensive-form special case was published earlier as `ProperEqExtensive.Sec21.expUtil_eq_U`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.1, p. 5 (PDF p. 7), paragraph after the definition of polytope games ('by multilinearity of the utility, it is easy to see that the utilities of each player depend only on the expectations').

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec21

open ProperEqExtensive Classical

theorem polytope_expect {ι : Type} [Fintype ι] {κ : ι → Type} [∀ i, Fintype (κ i)]
    (G : VGame ι κ) (hG : G.IsPolytopeGame) (π : ∀ i, ↥(G.V i) → ℝ)
    (hπ : NFGame.IsMixedProfile π) :
    (∀ i, G.toNF.expUtil i π = G.u i (G.expect π)) ∧
      (G.toNF.IsNash π ↔ ∀ (i : ι) (a : ↥(G.V i)),
        G.u i (Function.update (G.expect π) i (a : κ i → ℝ)) ≤ G.u i (G.expect π)) := by sorry

end ProperEqExtensive.Sec21
