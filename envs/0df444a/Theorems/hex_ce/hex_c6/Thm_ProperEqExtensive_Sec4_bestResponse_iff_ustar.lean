-- Prove2me | Theorems.hex_ce.hex_c6.Thm_ProperEqExtensive_Sec4_bestResponse_iff_ustar
-- name    : ProperEqExtensive.Sec4.bestResponse_iff_ustar
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:59:18.877165+00:00
-- url     : https://prove2.me/theorems/cec6ab2f-34ef-5832-83e9-e28abc4268f8
-- title:
--   $x_i$ is a best response iff $u_i(x)=u_i^\ast(\varnothing)$
-- statement:
--   Let $\Gamma$ be an extensive-form game in sequence form, $i$ a player, and $x$ a profile with $x_i\in X_i$, where $X_i$ is player $i$'s sequence-form polytope. Write $u^\ast_i(\sigma)$ for the value of LP (3) for player $i$'s utility vector $u_i(\cdot,x_{-i})$. Then $x_i$ is a best response to $x_{-i}$ if and only if it attains the LP (3) value at the empty sequence:
--
--   $$\Bigl(\forall y\in X_i:\ u_i(y,x_{-i})\le u_i(x)\Bigr)\iff u_i(x)=u^\ast_i(\varnothing).$$
--
--   This characterizes best responses through $u^\ast_i(\varnothing)=\max_{y\in X_i}\langle u_i(\cdot,x_{-i}),y\rangle$. It is the link between LP (3), used in Section 4 to define $\varepsilon$-sequentially proper best responses, and the usual best-response condition of Nash equilibrium.
--
--   **Formalization Note** The deviation $(y,x_{-i})$ is `Function.update x i y`, and $u^\ast_i(\varnothing)$ is `(Γ.T i).ustar (Γ.uvec i x) (Γ.T i).root`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 4, p. 9 (PDF p. 11): LP (3); Section 2.1: best responses in sequence form.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem bestResponse_iff_ustar (Γ : EFG) (i : Fin Γ.n) (x : Γ.Profile) (hx : x i ∈ (Γ.T i).seqPoly) :
    (∀ y ∈ (Γ.T i).seqPoly, Γ.U i (Function.update x i y) ≤ Γ.U i x) ↔
      Γ.U i x = (Γ.T i).ustar (Γ.uvec i x) (Γ.T i).root := by sorry

end ProperEqExtensive.Sec4
