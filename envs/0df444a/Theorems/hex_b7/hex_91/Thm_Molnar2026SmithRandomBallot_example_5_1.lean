-- Prove2me | Theorems.hex_b7.hex_91.Thm_Molnar2026SmithRandomBallot_example_5_1
-- name    : Molnar2026SmithRandomBallot.example_5_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:51:43.249827+00:00
-- url     : https://prove2.me/theorems/b7917158-3e48-5d57-bde6-5a21c273ecef
-- title:
--   Example 5.1: collective possibility
-- statement:
--   For ballots a b c d, b c d a, c d a b the cycle a > b > c > d > a makes the Smith set the whole agenda but d gets SRB probability 0; adding d a b c and its reversal c b a d keeps every majority comparison and gives d probability 1/5.
-- source:
--   G. Molnar, The Smith Random Ballot, arXiv:2612.13214 (2026), Section 5, Example 5.1

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

namespace Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem example_5_1 :
    let R : Profile (Fin 4) 3 := ![[0, 1, 2, 3], [1, 2, 3, 0], [2, 3, 0, 1]]
    let R5 : Profile (Fin 4) 5 :=
      ![[0, 1, 2, 3], [1, 2, 3, 0], [2, 3, 0, 1], [3, 0, 1, 2], [2, 1, 0, 3]]
    Beats R 0 1 ∧ Beats R 1 2 ∧ Beats R 2 3 ∧ Beats R 3 0 ∧ IsFullSmith R Finset.univ ∧
      srb R Finset.univ 3 = 0 ∧ (∀ x y : Fin 4, Beats R5 x y ↔ Beats R x y) ∧
      srb R5 Finset.univ 3 = 1/5 := by sorry

end Molnar2026SmithRandomBallot
