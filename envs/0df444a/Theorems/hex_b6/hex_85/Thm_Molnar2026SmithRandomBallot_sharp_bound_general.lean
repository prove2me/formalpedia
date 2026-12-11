-- Prove2me | Theorems.hex_b6.hex_85.Thm_Molnar2026SmithRandomBallot_sharp_bound_general
-- name    : Molnar2026SmithRandomBallot.sharp_bound_general
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:48:02.6719+00:00
-- url     : https://prove2.me/theorems/b6851a68-1775-5f83-a95f-ff760b97c98e
-- title:
--   Corollary 5.5 (viii): the bound (n - 1)/(2n) is sharp for every n
-- statement:
--   For every r >= 1, with r ballots a > b > c, r ballots b > c > a and one ballot c > a > b (n = 2r + 1 voters), the Smith set is {a, b, c} and both a and b have SRB probability r/(2r + 1) = (n - 1)/(2n).
-- source:
--   G. Molnar, The Smith Random Ballot, arXiv:2612.13214 (2026), Corollary 5.5 (viii), proof

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

namespace Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem sharp_bound_general (r : ℕ) (hr : 1 ≤ r) :
    let R : Profile (Fin 3) (2 * r + 1) := fun i =>
      if i.val < r then [0, 1, 2] else if i.val < 2 * r then [1, 2, 0] else [2, 0, 1]
    IsFullSmith R Finset.univ ∧ srb R Finset.univ 0 = (r : ℚ) / (2 * r + 1) ∧
      srb R Finset.univ 1 = (r : ℚ) / (2 * r + 1) := by sorry

end Molnar2026SmithRandomBallot
