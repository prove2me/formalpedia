-- Prove2me | Theorems.hex_a8.hex_00.Thm_Molnar2026SmithRandomBallot_condorcet_not_strategyproof_three
-- name    : Molnar2026SmithRandomBallot.condorcet_not_strategyproof_three
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:51:17.857754+00:00
-- url     : https://prove2.me/theorems/a80063d7-ea03-55f8-b050-8dfe70f35732
-- title:
--   Proposition 6.1 for three voters and three candidates
-- statement:
--   With candidates {0, 1, 2} and three voters, no lottery-valued rule electing every Condorcet winner with certainty is strategy-proof.
-- source:
--   G. Molnar, The Smith Random Ballot, arXiv:2612.13214 (2026), Proposition 6.1, case n = 3

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

namespace Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem condorcet_not_strategyproof_three (F : Finset (Fin 3) → Profile (Fin 3) 3 → Fin 3 → ℚ)
    (hlot : ∀ (A : Finset (Fin 3)) (R : Profile (Fin 3) 3), A.Nonempty → IsProfileOn A R →
      IsLottery A (F A R))
    (hcond : ∀ (A : Finset (Fin 3)) (R : Profile (Fin 3) 3) (x : Fin 3), IsProfileOn A R →
      IsCondorcetWinner R A x → F A R x = 1) :
    ¬ ∀ (A : Finset (Fin 3)) (R R' : Profile (Fin 3) 3) (i : Fin 3), IsProfileOn A R →
      IsProfileOn A R' → (∀ j, j ≠ i → R' j = R j) → ∀ u : Fin 3 → ℚ, Represents (R i) u →
      expUtil A u (F A R') ≤ expUtil A u (F A R) := by sorry

end Molnar2026SmithRandomBallot
