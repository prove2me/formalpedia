-- Prove2me | Theorems.hex_a8.hex_c8.Thm_ProperEqExtensive_PPE_identical_interest_potential
-- name    : ProperEqExtensive.PPE.identical_interest_potential
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:34:00.222586+00:00
-- url     : https://prove2.me/theorems/a8c85d2b-7be0-557b-a670-d8bc30840717
-- title:
--   Identical-interest extensive-form games are potential games
-- statement:
--   Let $\Gamma$ be an extensive-form game of identical interest: all players share the same utility function, $u_i=u_j$ for all players $i,j$. Then $\Gamma$ is an exact potential game on pure profiles. Indeed, the common utility $\Phi=u_1$ satisfies
--
--   $$u_i(a,s_{-i})-u_i(s)=\Phi(a,s_{-i})-\Phi(s)\qquad\text{for all } i,\ s,\ a .$$
--
--   Identical-interest (team) games are the basic example of potential games. This lemma places them inside the potential-game class of Theorem 5.7. The results proved there for potential games (existence of pure proper equilibria, the finite improvement property, local-search structure) therefore apply to identical-interest extensive-form games in particular.
--
--   **Formalization Note** The hypothesis is equality of the functions `Γ.U i` on all profiles, and the conclusion is `EFG.IsPotential`. A game with no players is trivially a potential game.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.1 (identical-interest polytope games) and Section 5 (Theorem 5.7, potential games).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.PPE

open ProperEqExtensive

theorem identical_interest_potential (Γ : EFG) (h : ∀ i j, Γ.U i = Γ.U j) : Γ.IsPotential := by sorry

end ProperEqExtensive.PPE
