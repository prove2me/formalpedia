-- Prove2me | Theorems.hex_6f.hex_b7.Thm_ProperEqExtensive_T57_pe_decoupled_polytime
-- name    : ProperEqExtensive.T57.pe_decoupled_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:51:27.96272+00:00
-- url     : https://prove2.me/theorems/6fb7dc02-e84d-5e61-924e-be76a1ed0132
-- title:
--   Exact proper equilibria of decoupled games in polynomial time
-- statement:
--   This theorem extends `ProperEqExtensive.T57.pe_one_player_polytime` from one-player games to **decoupled** extensive-form games, a special case of the setting of Theorem 5.7 of the source.
--
--   Let $\Gamma$ be an $n$-player extensive-form game in sequence form, with sequence-form strategy sets $X_1,\dots,X_n$. Player $i$'s utility is linear in $x_i$: $u_i(x)=\langle u_i(x_{-i}),x_i\rangle$. Call $\Gamma$ *decoupled* if every player's utility vector does not depend on the profile:
--   $$
--   u_i(x)=u_i(y)\qquad\text{for all players } i \text{ and all profiles } x,y .
--   $$
--   Then each player faces a fixed linear objective over her own tree.
--
--   **Claim.** There is a polynomial-time computable map $P$ on bit strings with the following property. For every decoupled game $\Gamma$ and every string $r$, $P(\langle\Gamma\rangle\, r)$ is the encoding of a rational profile $x$ that is an **exact** normal-form proper equilibrium of $\Gamma$.
--
--   So for decoupled games an exact normal-form proper equilibrium can be computed in polynomial time, and the problem lies in every class of Theorem 5.7 (FIXP$_a$, PPAD, PLS, CLS). Decoupled games are potential games, so this covers instances of clauses (3) and (4) of Theorem 5.7 that are not one-player games.
--
--   **Formalization Note** The input may carry an arbitrary suffix $r$, as in the one-player version. Decoupledness is stated semantically, over all real profiles.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Theorem 5.7 and Lemma 5.6 context (PDF pp. 14-15).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.T57

open ProperEqExtensive

theorem pe_decoupled_polytime : ∃ P : List Bool → List Bool, CookPvsNP.PolyTimeComputable P ∧
    ∀ (Γ : EFG), (∀ i (x y : Γ.Profile), Γ.uvec i x = Γ.uvec i y) → ∀ (r : List Bool),
      ∃ xq : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℚ,
      P (Γ.enc ++ r) = Γ.encProfile xq ∧ Γ.IsNFProperEqPoint (Γ.ofRat xq) := by sorry

end ProperEqExtensive.T57
