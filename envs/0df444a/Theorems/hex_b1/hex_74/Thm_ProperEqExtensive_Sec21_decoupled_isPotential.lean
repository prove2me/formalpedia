-- Prove2me | Theorems.hex_b1.hex_74.Thm_ProperEqExtensive_Sec21_decoupled_isPotential
-- name    : ProperEqExtensive.Sec21.decoupled_isPotential
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:10:27.335771+00:00
-- url     : https://prove2.me/theorems/b174da91-ded7-57c6-8646-f0716d0e180d
-- title:
--   Decoupled extensive-form games are exact potential games
-- statement:
--   A decoupled extensive-form game is an exact potential game in the sense used for Theorem 5.7(3).
--
--   Let $\Gamma$ be an extensive-form game in sequence form. Suppose every player's utility vector $u_i$ does not depend on the profile, so that player $i$'s utility $U_i(x)=\langle u_i,x_i\rangle$ depends only on $x_i$. Then $\Gamma$ is an exact potential game: the function
--   $$
--   \Phi(s)=\sum_{j=1}^n U_j(s)
--   $$
--   on pure profiles $s$ satisfies
--   $$
--   U_i(a,s_{-i})-U_i(s)=\Phi(a,s_{-i})-\Phi(s)
--   $$
--   for every player $i$, every pure profile $s$ and every pure strategy $a$ of player $i$.
--
--   In particular, every one-player game is a potential game. So the one-player membership results for Theorem 5.7 are special cases of the potential-game clauses (3) and (4).
--
--   **Formalization Note** Decoupledness is `∀ i x y, Γ.uvec i x = Γ.uvec i y`, and `EFG.IsPotential` is the exact-potential property on pure sequence-form profiles.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 5 potential games (Theorem 5.7(3)-(4), PDF p. 18).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec21

open ProperEqExtensive

theorem decoupled_isPotential (Γ : EFG) (hdec : ∀ i (x y : Γ.Profile), Γ.uvec i x = Γ.uvec i y) :
    Γ.IsPotential := by sorry

end ProperEqExtensive.Sec21
