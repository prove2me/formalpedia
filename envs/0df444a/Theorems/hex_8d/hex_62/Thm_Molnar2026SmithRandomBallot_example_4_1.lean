-- Prove2me | Theorems.hex_8d.hex_62.Thm_Molnar2026SmithRandomBallot_example_4_1
-- name    : Molnar2026SmithRandomBallot.example_4_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:51:30.699715+00:00
-- url     : https://prove2.me/theorems/8d62c1f1-0c25-5496-ad9a-edf2556c121c
-- title:
--   Example 4.1: four candidates, five voters
-- statement:
--   For the five ballots a b c d, b d c a, c a d b, d b c a, c a b d: a > b > c > a, each of a, b, c beats d by 3 to 2, the Smith set is {a, b, c}, the random ballot gives (1/5, 1/5, 2/5, 1/5) and SRB gives (1/5, 2/5, 2/5, 0).
-- source:
--   G. Molnar, The Smith Random Ballot, arXiv:2612.13214 (2026), Section 4, Example 4.1

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

namespace Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem example_4_1 :
    let R : Profile (Fin 4) 5 := ![[0, 1, 2, 3], [1, 3, 2, 0], [2, 0, 3, 1], [3, 1, 2, 0], [2, 0, 1, 3]]
    Beats R 0 1 ∧ Beats R 1 2 ∧ Beats R 2 0 ∧
      (∀ x : Fin 4, x ≠ 3 → support R x 3 = 3 ∧ support R 3 x = 2) ∧
      smith R Finset.univ = {0, 1, 2} ∧
      randomBallot R Finset.univ 0 = 1/5 ∧ randomBallot R Finset.univ 1 = 1/5 ∧
      randomBallot R Finset.univ 2 = 2/5 ∧ randomBallot R Finset.univ 3 = 1/5 ∧
      srb R Finset.univ 0 = 1/5 ∧ srb R Finset.univ 1 = 2/5 ∧ srb R Finset.univ 2 = 2/5 ∧
      srb R Finset.univ 3 = 0 := by sorry

end Molnar2026SmithRandomBallot
