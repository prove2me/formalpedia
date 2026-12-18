-- Prove2me | Theorems.hex_7a.hex_ca.Thm_ProperEqExtensive_Sec21_properBR_point
-- name    : ProperEqExtensive.Sec21.properBR_point
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:16:22.306382+00:00
-- url     : https://prove2.me/theorems/7aca13cd-e2a2-5b78-a647-a98cc63abfc4
-- title:
--   An $\varepsilon$-proper mixed best response gives an $\varepsilon$-proper best-response point (Definitions 2.4 → 3.1)
-- statement:
--   Let $\Gamma$ be an extensive-form game in sequence form with pure sequence-form strategy sets $S_i$ and multilinear utilities. Let $\pi$ be a profile of strategies on the pure strategies, with expected sequence-form points $\bar x_j=\sum_{s\in S_j}\pi_j(s)\,s$. Suppose that, in the normal form of $\Gamma$, $\pi_i$ is an $\varepsilon$-proper best response to $\pi_{-i}$ (Definition 2.4). Then the point $\bar x_i$ is an $\varepsilon$-proper best response in the sense of Definition 3.1 to the utility vector $u=u_i(\cdot,\bar x_{-i})\in\mathbb R^{\Sigma_i}$:
--
--   $$\bar x_i=\sum_{s\in S_i}\lambda(s)\,s\quad\text{for a full-support distribution }\lambda\text{ on }S_i\text{ with}\quad \langle u,s\rangle<\langle u,s'\rangle\ \Longrightarrow\ \lambda(s)\le\varepsilon\,\lambda(s').$$
--
--   The paper overloads best-response notions from mixed strategies to points of the polytope (Section 2.1). This lemma makes the overloading precise for extensive-form games. A player's payoff from a pure strategy $s$ against the opponents' mixed strategies is the linear functional $\langle u_i(\cdot,\bar x_{-i}),s\rangle$ of the opponents' expected points, so Definition 2.4 for $\pi_i$ becomes Definition 3.1 for $\bar x_i$, with $\lambda=\pi_i$.
--
--   **Formalization Note** The utility vector is `EFG.uvec i x̄`, the inner product is `ip`, and Definition 3.1 is `IsEpsProperBRVert` over the finite set `(Γ.T i).pure`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.1, p. 5 (PDF p. 7), the overloading of best responses to points of the polytope, together with Definition 2.4 (p. 4) and Definition 3.1 (p. 7).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec21

open ProperEqExtensive NFGame Classical

theorem properBR_point (Γ : EFG) (ε : ℝ) (i : Fin Γ.n) (π : ∀ j, ↥(Γ.toVGame.V j) → ℝ)
    (h : Γ.toVGame.toNF.IsEpsProperBR ε i π) :
    IsEpsProperBRVert (Γ.T i).pure (Γ.uvec i (fun j => Γ.toVGame.expect π j)) ε
      (Γ.toVGame.expect π i) := by sorry

end ProperEqExtensive.Sec21
