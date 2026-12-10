-- Prove2me | Theorems.hex_83.hex_18.Thm_Molnar2026SmithRandomBallot_example_5_6
-- name    : Molnar2026SmithRandomBallot.example_5_6
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:51:56.478912+00:00
-- url     : https://prove2.me/theorems/83188650-6718-5810-bb06-f4221c55bc3f
-- title:
--   Example 5.6: nonwinner withdrawal
-- statement:
--   For ballots a b c d, b d a c, c d a b the cycle a > b > c > d > a holds, SRB gives (1/3, 1/3, 1/3, 0), and after d withdraws a is the Condorcet winner with probability 1.
-- source:
--   G. Molnar, The Smith Random Ballot, arXiv:2612.13214 (2026), Section 5, Example 5.6

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

namespace Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem example_5_6 :
    let R : Profile (Fin 4) 3 := ![[0, 1, 2, 3], [1, 3, 0, 2], [2, 3, 0, 1]]
    Beats R 0 1 ∧ Beats R 1 2 ∧ Beats R 2 3 ∧ Beats R 3 0 ∧ IsFullSmith R Finset.univ ∧
      srb R Finset.univ 0 = 1/3 ∧ srb R Finset.univ 1 = 1/3 ∧ srb R Finset.univ 2 = 1/3 ∧
      srb R Finset.univ 3 = 0 ∧
      IsCondorcetWinner (restrict R {0, 1, 2}) {0, 1, 2} 0 ∧
      srb (restrict R {0, 1, 2}) {0, 1, 2} 0 = 1 := by sorry

end Molnar2026SmithRandomBallot
