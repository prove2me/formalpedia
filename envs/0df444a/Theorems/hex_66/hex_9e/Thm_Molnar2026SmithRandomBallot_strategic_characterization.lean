-- Prove2me | Theorems.hex_66.hex_9e.Thm_Molnar2026SmithRandomBallot_strategic_characterization
-- name    : Molnar2026SmithRandomBallot.strategic_characterization
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:46:02.122924+00:00
-- url     : https://prove2.me/theorems/669e830e-a945-586e-a418-4b26b92a5f40
-- title:
--   Theorem 6.3: SRB is the unique Smith-efficient, anonymous, clone-contracting, Smith-preserving strategy-proof rule
-- statement:
--   Fix an odd n >= 3 and an infinite universe. A lottery-valued family F is Smith-efficient, anonymous, satisfies subordinate-clone contraction, and no voter can raise her expected utility (for any utility representing her sincere ranking) by a misreport that keeps the Smith set, if and only if F is the Smith Random Ballot.
-- source:
--   G. Molnar, The Smith Random Ballot, arXiv:2612.13214 (2026), Theorem 6.3

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

namespace Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem strategic_characterization {α : Type*} [DecidableEq α] [Infinite α] (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n)
    (F : Finset α → Profile α n → α → ℚ)
    (hF : ∀ (A : Finset α) (R : Profile α n), A.Nonempty → IsProfileOn A R →
      IsLottery A (F A R)) :
    ((∀ (A : Finset α) (R : Profile α n), A.Nonempty → IsProfileOn A R →
        ∀ x, x ∉ smith R A → F A R x = 0) ∧
      (∀ (A : Finset α) (R : Profile α n) (σ : Equiv.Perm (Fin n)), A.Nonempty →
        IsProfileOn A R → F A (R ∘ σ) = F A R) ∧
      (∀ (A : Finset α) (R : Profile α n) (c d : α), A.Nonempty → IsProfileOn A R → c ∈ A →
        d ∈ A → IsSubordinateClone R c d → F A R = F (A.erase d) (restrict R (A.erase d))) ∧
      (∀ (A : Finset α) (R R' : Profile α n) (i : Fin n), A.Nonempty → IsProfileOn A R →
        IsProfileOn A R' → (∀ j, j ≠ i → R' j = R j) → smith R' A = smith R A →
        ∀ u : α → ℚ, Represents (R i) u → expUtil A u (F A R') ≤ expUtil A u (F A R))) ↔
    ∀ (A : Finset α) (R : Profile α n), A.Nonempty → IsProfileOn A R → F A R = srb R A := by sorry

end Molnar2026SmithRandomBallot
