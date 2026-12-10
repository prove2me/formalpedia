-- Prove2me | Theorems.hex_6e.hex_89.Thm_Molnar2026SmithRandomBallot_example_B_majority_exclusion
-- name    : Molnar2026SmithRandomBallot.example_B_majority_exclusion
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:53:00.995254+00:00
-- url     : https://prove2.me/theorems/6e891e76-503a-521a-a73c-51b7be1439e7
-- title:
--   Appendix B: independence example for contraction-based majority exclusion
-- statement:
--   For ballots d a b c, b c a d, c a b d: a, b, c cycle and each beats d, there is no Condorcet winner, withdrawing any of a, b, c creates a Condorcet winner who beats d, and d has random-ballot probability 1/3.
-- source:
--   G. Molnar, The Smith Random Ballot, arXiv:2612.13214 (2026), Appendix B, independence of (A5)

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

namespace Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem example_B_majority_exclusion :
    let R : Profile (Fin 4) 3 := ![[3, 0, 1, 2], [1, 2, 0, 3], [2, 0, 1, 3]]
    Beats R 0 1 ∧ Beats R 1 2 ∧ Beats R 2 0 ∧ Beats R 0 3 ∧ Beats R 1 3 ∧ Beats R 2 3 ∧
      (∀ x : Fin 4, ¬ IsCondorcetWinner R Finset.univ x) ∧
      (∀ e : Fin 4, e ≠ 3 → ∃ x, IsCondorcetWinner (restrict R (Finset.univ.erase e))
        (Finset.univ.erase e) x ∧ Beats R x 3) ∧
      randomBallot R Finset.univ 3 = 1/3 := by sorry

end Molnar2026SmithRandomBallot
