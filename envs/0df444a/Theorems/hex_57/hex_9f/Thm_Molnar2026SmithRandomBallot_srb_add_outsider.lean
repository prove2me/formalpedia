-- Prove2me | Theorems.hex_57.hex_9f.Thm_Molnar2026SmithRandomBallot_srb_add_outsider
-- name    : Molnar2026SmithRandomBallot.srb_add_outsider
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:51:03.910125+00:00
-- url     : https://prove2.me/theorems/579f3439-d0fd-5372-a04a-eb986418cd6e
-- title:
--   Proposition C.2: adding a candidate beaten by the whole Smith set
-- statement:
--   Adding a new candidate d whom every member of the original Smith set beats (ballots restricted to the old agenda unchanged) keeps the Smith set and every other candidate's SRB probability.
-- source:
--   G. Molnar, The Smith Random Ballot, arXiv:2612.13214 (2026), Appendix C, Proposition C.2 (second part); Corollary 5.5 (xii)

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

namespace Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem srb_add_outsider {n : ℕ} {A : Finset α} {R R' : Profile α n} (hA : A.Nonempty) {d : α}
    (hdA : d ∉ A) (hres : restrict R' A = R) (hbeat : ∀ x ∈ smith R A, Beats R' x d) :
    smith R' (insert d A) = smith R A ∧ ∀ y, y ≠ d → srb R' (insert d A) y = srb R A y := by sorry

end Molnar2026SmithRandomBallot
