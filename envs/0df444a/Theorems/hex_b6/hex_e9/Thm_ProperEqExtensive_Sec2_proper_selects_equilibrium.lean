-- Prove2me | Theorems.hex_b6.hex_e9.Thm_ProperEqExtensive_Sec2_proper_selects_equilibrium
-- name    : ProperEqExtensive.Sec2.proper_selects_equilibrium
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:59:01.041989+00:00
-- url     : https://prove2.me/theorems/b6e9f912-58a2-5d1a-b65d-e9e6b7e6e713
-- title:
--   Properness selects among perfect equilibria (Myerson's example)
-- statement:
--   There is a two-player normal-form game with three pure strategies per player that has both a proper equilibrium $\pi^p$ and a perfect equilibrium $\pi^m$ that is **not** proper (Definition 2.5):
--
--   $$\pi^p\in\mathrm{Prop}(G),\qquad \pi^m\in\mathrm{Perf}(G)\setminus\mathrm{Prop}(G).$$
--
--   So properness is a selection device among perfect equilibria: it keeps some perfect equilibria and discards others. Appendix A makes the same point for extensive-form games, where the sensible equilibrium is the unique normal-form proper equilibrium while a non-sensible one survives quasi-perfection. This is the phenomenon motivating the paper's focus on computing proper rather than merely perfect equilibria.
--
--   **Formalization Note** The witness is Myerson's game, in which both players receive $A(s_1,s_2)$ with
--   $$A=\begin{pmatrix}1&0&-9\\0&0&-7\\-9&-7&-7\end{pmatrix}.$$
--   In it, $\pi^p$ is the profile where both play their first strategy and $\pi^m$ the profile where both play their middle strategy. The statement is existential over `NFGame (Fin 2) (fun _ => Fin 3)` and the two profiles.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Appendix A, p. 19 (PDF p. 21), with Definitions 2.3-2.5, p. 5; the witness game is from Myerson (1978), Refinements of the Nash equilibrium concept, Int. J. Game Theory 7, p. 78.

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem proper_selects_equilibrium :
    ∃ (G : NFGame (Fin 2) (fun _ => Fin 3)) (πp πm : ∀ _ : Fin 2, Fin 3 → ℝ),
      G.IsProperEq πp ∧ G.IsPerfectEq πm ∧ ¬ G.IsProperEq πm := by sorry

end ProperEqExtensive.Sec2
