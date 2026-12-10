-- Prove2me | Theorems.hex_ab.hex_98.Thm_Molnar2026SmithRandomBallot_smith_conditioned_characterization
-- name    : Molnar2026SmithRandomBallot.smith_conditioned_characterization
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:45:36.881586+00:00
-- url     : https://prove2.me/theorems/ab984874-d87f-574b-831a-b57f07d0c5eb
-- title:
--   Corollary A.10: SRB = anonymity + Smith-stable responsiveness + Smith-never-top contraction
-- statement:
--   Fix an odd n >= 3 and an infinite universe. A lottery-valued family F on all profiles is the Smith Random Ballot if and only if it satisfies voter anonymity, Smith-stable pairwise responsiveness (Definition A.8) and Smith-never-top contraction (Definition A.9).
-- source:
--   G. Molnar, The Smith Random Ballot, arXiv:2612.13214 (2026), Appendix A, Corollary A.10 with Definitions A.8 and A.9

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

namespace Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem smith_conditioned_characterization {α : Type*} [DecidableEq α] [Infinite α] (n : ℕ) (hn : Odd n)
    (h3 : 3 ≤ n) (F : Finset α → Profile α n → α → ℚ)
    (hF : ∀ (A : Finset α) (R : Profile α n), A.Nonempty → IsProfileOn A R →
      IsLottery A (F A R)) :
    ((∀ (A : Finset α) (R : Profile α n) (σ : Equiv.Perm (Fin n)), A.Nonempty →
        IsProfileOn A R → F A (R ∘ σ) = F A R) ∧
      (∀ (A : Finset α) (R R' : Profile α n) (i : Fin n) (x y : α), A.Nonempty →
        IsProfileOn A R → IsProfileOn A R' → (∀ j, j ≠ i → R' j = R j) →
        smith R' A = smith R A → top (R i) (smith R A) = some x →
        top (R' i) (smith R A) = some y →
        ∀ z ∈ smith R A, z ≠ x → z ≠ y → F A R' z = F A R z) ∧
      (∀ (A : Finset α) (R : Profile α n) (d : α), A.Nonempty → IsProfileOn A R →
        2 ≤ A.card → d ∈ A → (∀ i, top (R i) (smith R A) ≠ some d) →
        smith (restrict R (A.erase d)) (A.erase d) = (smith R A).erase d →
        F A R = F (A.erase d) (restrict R (A.erase d)))) ↔
    ∀ (A : Finset α) (R : Profile α n), A.Nonempty → IsProfileOn A R → F A R = srb R A := by sorry

end Molnar2026SmithRandomBallot
