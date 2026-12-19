-- Prove2me | Theorems.hex_79.hex_b0.Thm_ProperEqExtensive_Sec2_perfectEq_not_properEq
-- name    : ProperEqExtensive.Sec2.perfectEq_not_properEq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:53:33.807962+00:00
-- url     : https://prove2.me/theorems/79b0b6e2-4571-5d92-81e6-192b2f3e9335
-- title:
--   Proper equilibria are a strict refinement of perfect equilibria
-- statement:
--   There is a two-player normal-form game, in which each player has three pure strategies, with a perfect equilibrium that is not a proper equilibrium (Definition 2.5).
--
--   Concretely, if $\mathrm{Perf}(G)$ and $\mathrm{Prop}(G)$ denote the sets of perfect and proper equilibria of a game $G$, then every proper equilibrium is perfect, but
--
--   $$\mathrm{Prop}(G)\subsetneq\mathrm{Perf}(G)\quad\text{for some } G .$$
--
--   This is the strictness claim of Appendix A: in normal-form games quasi-perfect equilibria coincide with normal-form perfect equilibria, so "QPEs are a superset of normal-form proper equilibria" is strict already there. Proper equilibrium is therefore a genuine refinement of perfect equilibrium, which is why computing it needs its own complexity analysis.
--
--   **Formalization Note** The witness is Myerson's game: both players receive $A(s_1,s_2)$ with
--   $$A=\begin{pmatrix}1&0&-9\\0&0&-7\\-9&-7&-7\end{pmatrix},$$
--   and the equilibrium has both players play their middle strategy. The statement is existential: `NFGame (Fin 2) (fun _ => Fin 3)` is the game and `πs` the profile.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Appendix A, p. 19 (PDF p. 21) ("the inclusion can be strict ... in normal-form games, where QPEs are equivalent to normal-form perfect equilibria"), with Definitions 2.3-2.5, p. 5; the witness game is from Myerson (1978), Refinements of the Nash equilibrium concept, Int. J. Game Theory 7, p. 78.

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem perfectEq_not_properEq :
    ∃ (G : NFGame (Fin 2) (fun _ => Fin 3)) (πs : ∀ _ : Fin 2, Fin 3 → ℝ),
      G.IsPerfectEq πs ∧ ¬ G.IsProperEq πs := by sorry

end ProperEqExtensive.Sec2
