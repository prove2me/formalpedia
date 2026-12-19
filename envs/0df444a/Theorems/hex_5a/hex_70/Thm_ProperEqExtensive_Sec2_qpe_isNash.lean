-- Prove2me | Theorems.hex_5a.hex_70.Thm_ProperEqExtensive_Sec2_qpe_isNash
-- name    : ProperEqExtensive.Sec2.qpe_isNash
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:31:50.310879+00:00
-- url     : https://prove2.me/theorems/5a70d18a-91fe-55c6-8365-97675a8b3f4d
-- title:
--   Quasi-perfect equilibria are Nash equilibria
-- statement:
--   Quasi-perfect equilibria are Nash equilibria (Figure 3 of the source: quasi-perfect equilibria refine Nash equilibria).
--
--   Let $\Gamma$ be an extensive-form game with perfect recall in sequence form. Player $i$ has sequence-form polytope $X_i$, and $u_i(\cdot,x_{-i})\in\mathbb R^{\Sigma_i}$ is player $i$'s utility vector against the other players' strategies, so that player $i$'s expected utility is $\langle u_i(\cdot,x_{-i}),x_i\rangle$. If $x$ is a quasi-perfect equilibrium of $\Gamma$, then for every player $i$, $x_i\in X_i$ and
--   $$\langle u_i(\cdot,x_{-i}),\,y\rangle\le\langle u_i(\cdot,x_{-i}),\,x_i\rangle\qquad\text{for all }y\in X_i .$$
--   That is, each $x_i$ is a best response to $x_{-i}$, so $x$ is a Nash equilibrium.
--
--   Figure 3 of the source places quasi-perfect equilibria below sequential, subgame-perfect and Nash equilibria. Together with the fact that normal-form proper equilibria are quasi-perfect, this shows that the equilibria computed in Theorem 5.7 are in particular Nash equilibria.
--
--   **Formalization Note** Quasi-perfection is `EFG.IsQuasiPerfectEq` from the platform definition `ProperEqExtensive_QPE`, and $u_i(\cdot,x_{-i})$ is `Γ.uvec i x`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Appendix B, Figure 3 (p. 20, PDF p. 22); van Damme (1984).

import Mathlib
import Definitions.hex_df.hex_11.Def_ProperEqExtensive_QPE

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem qpe_isNash (Γ : EFG) (x : Γ.Profile) (h : Γ.IsQuasiPerfectEq x) :
    ∀ i, x i ∈ (Γ.T i).seqPoly ∧
      ∀ y ∈ (Γ.T i).seqPoly, ip (Γ.uvec i x) y ≤ ip (Γ.uvec i x) (x i) := by sorry

end ProperEqExtensive.Sec2
