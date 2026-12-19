-- Prove2me | Theorems.hex_55.hex_60.Thm_ProperEqExtensive_AppB_nf_quasiProper_iff
-- name    : ProperEqExtensive.AppB.nf_quasiProper_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:04:28.694076+00:00
-- url     : https://prove2.me/theorems/5560119c-bf07-5ef4-b302-cc38f378898d
-- title:
--   In normal-form games, quasi-proper $=$ normal-form proper
-- statement:
--   In normal-form games, quasi-proper equilibria coincide with normal-form proper equilibria.
--
--   Let $G$ be a finite normal-form game with $n$ players, where player $i$ has the pure strategies $\{0,\dots,a_i\}$ and rational utilities $u_i(s)$. View $G$ as an extensive-form game in sequence form. Each player has a single decision point at the root, with the $a_i+1$ pure strategies as its actions, so player $i$'s sequences are the empty sequence $\varnothing$ and the actions. For every sequence-form profile $x$ of this game,
--
--   $$
--   x \text{ is a quasi-proper equilibrium} \iff x \text{ is a normal-form proper equilibrium}.
--   $$
--
--   Figure 3 of the source places quasi-proper equilibria strictly between quasi-perfect and normal-form proper equilibria for general extensive-form games. When every player moves only once, as in a normal-form game, the quasi-proper condition compares every pair of actions and the two notions collapse. This is the quasi-proper analogue of the remark in Appendix A that quasi-perfect equilibria of normal-form games are exactly the normal-form perfect equilibria.
--
--   **Formalization Note** The game is `nfEFG n a u` (platform definition `ProperEqExtensive_NFEmbed`). Quasi-proper equilibria are `EFG.IsQuasiProperEq` (platform definition `ProperEqExtensive_QuasiProper`), and normal-form proper equilibria are `EFG.IsNFProperEqPoint`, i.e. limits of expected sequence-form points of $\epsilon$-proper mixed profiles of the induced normal form.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Appendix A (p. 19, PDF p. 21: QPE = NF perfect in normal-form games) and Appendix B, Figure 3 (p. 20, PDF p. 22); van Damme 1984 (quasi-proper equilibria).

import Mathlib
import Definitions.hex_40.hex_0e.Def_ProperEqExtensive_QuasiProper
import Definitions.hex_85.hex_d9.Def_ProperEqExtensive_NFEmbed

namespace ProperEqExtensive.AppB

open ProperEqExtensive

theorem nf_quasiProper_iff (n : ℕ) (a : Fin n → ℕ) (u : Fin n → (∀ i, Fin (a i + 1)) → ℚ)
    (x : (nfEFG n a u).Profile) :
    (nfEFG n a u).IsQuasiProperEq x ↔ (nfEFG n a u).IsNFProperEqPoint x := by sorry

end ProperEqExtensive.AppB
