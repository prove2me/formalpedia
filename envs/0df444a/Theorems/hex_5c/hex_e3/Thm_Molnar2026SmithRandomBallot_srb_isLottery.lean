-- Prove2me | Theorems.hex_5c.hex_e3.Thm_Molnar2026SmithRandomBallot_srb_isLottery
-- name    : Molnar2026SmithRandomBallot.srb_isLottery
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:49:02.408673+00:00
-- url     : https://prove2.me/theorems/5ce36055-5dc6-5f7c-afe6-7ec1b1e86369
-- title:
--   Section 4: SRB is a lottery
-- statement:
--   For n >= 1 and a profile of complete rankings of a nonempty agenda A, the SRB probabilities are nonnegative, vanish off A and sum to 1.
-- source:
--   G. Molnar, The Smith Random Ballot, arXiv:2612.13214 (2026), Section 4 (the rule)

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

namespace Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem srb_isLottery {n : ℕ} {A : Finset α} {R : Profile α n} (hn : 0 < n) (hA : A.Nonempty)
    (hR : IsProfileOn A R) : IsLottery A (srb R A) := by sorry

end Molnar2026SmithRandomBallot
