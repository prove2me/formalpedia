-- Prove2me | Theorems.hex_d9.hex_2d.Thm_ProperEqExtensive_Sec21_expUtil_eq_U
-- name    : ProperEqExtensive.Sec21.expUtil_eq_U
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:02:27.01874+00:00
-- url     : https://prove2.me/theorems/d92d8630-1c01-5cc2-b2d4-0a4ffc1af6c0
-- title:
--   Expected utility depends only on expected sequence-form points
-- statement:
--   Let $\Gamma$ be an extensive-form game in sequence form, with players $j=1,\dots,n$, pure sequence-form strategy sets $S_j\subset\{0,1\}^{\Sigma_j}$, and multilinear utilities
--
--   $$U_i(x)=\sum_{z}\mathrm{pay}_i(z)\prod_{j}x_j[\sigma_j(z)]$$
--
--   (sum over terminal terms $z$, where $\sigma_j(z)$ is player $j$'s sequence leading to $z$). For any weights $\pi_j:S_j\to\mathbb R$ (in particular any mixed strategies), the expected normal-form utility equals the sequence-form utility evaluated at the expected points:
--
--   $$\sum_{s\in\prod_j S_j}\Big(\prod_j\pi_j(s_j)\Big)U_i(s)=U_i\big(\bar x_1,\dots,\bar x_n\big),\qquad \bar x_j=\sum_{s_j\in S_j}\pi_j(s_j)\,s_j.$$
--
--   This is the observation in Section 2.1 of the paper that, by multilinearity, a player's utility in a polytope game depends only on the expectations $\mathbb E_{s\sim\lambda}s$ of the mixed strategies. It justifies representing mixed strategies of an extensive-form game by their sequence-form points.
--
--   **Formalization Note** The left side is `NFGame.expUtil` of the represented normal-form game `Γ.toVGame.toNF`. The expected point is `VGame.expect`, and no normalisation or nonnegativity of $\pi$ is needed.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.1, p. 5 (PDF p. 7): 'for polytope games, by multilinearity of the utility, it is easy to see that the utilities of each player depend only on the expectations'.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec21

open ProperEqExtensive NFGame

theorem expUtil_eq_U (Γ : EFG) (i : Fin Γ.n) (π : ∀ j, ↥(Γ.toVGame.V j) → ℝ) :
    Γ.toVGame.toNF.expUtil i π = Γ.U i (fun j => Γ.toVGame.expect π j) := by sorry

end ProperEqExtensive.Sec21
