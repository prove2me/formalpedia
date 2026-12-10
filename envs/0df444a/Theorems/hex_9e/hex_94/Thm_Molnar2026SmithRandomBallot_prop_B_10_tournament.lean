-- Prove2me | Theorems.hex_9e.hex_94.Thm_Molnar2026SmithRandomBallot_prop_B_10_tournament
-- name    : Molnar2026SmithRandomBallot.prop_B_10_tournament
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:54:02.026831+00:00
-- url     : https://prove2.me/theorems/9e941ba1-2acd-5254-8254-4eaf746cfcae
-- title:
--   Proposition B.10: the ten-candidate tournament is strongly connected
-- statement:
--   For the three rankings of Proposition B.10, the Smith set is all ten candidates, every candidate other than 6 and 9 beats 0, and 6 > 1, 9 > 1, 1 > 0.
-- source:
--   G. Molnar, The Smith Random Ballot, arXiv:2612.13214 (2026), Appendix B, Proposition B.10 (first part)

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

namespace Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem prop_B_10_tournament :
    let R : Profile (Fin 10) 3 := ![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2],
      [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]]
    IsFullSmith R Finset.univ ∧ (∀ x : Fin 10, x ≠ 0 → (Beats R x 0 ↔ x ≠ 6 ∧ x ≠ 9)) ∧
      Beats R 6 1 ∧ Beats R 9 1 ∧ Beats R 1 0 := by sorry

end Molnar2026SmithRandomBallot
