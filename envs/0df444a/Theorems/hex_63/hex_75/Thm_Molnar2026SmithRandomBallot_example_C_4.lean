-- Prove2me | Theorems.hex_63.hex_75.Thm_Molnar2026SmithRandomBallot_example_C_4
-- name    : Molnar2026SmithRandomBallot.example_C_4
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:52:09.175054+00:00
-- url     : https://prove2.me/theorems/637547c1-623c-5763-910a-0026515e0c46
-- title:
--   Example C.4: cloning versus composition consistency
-- statement:
--   For ballots a b1 b2 c, b2 b1 c a, c a b1 b2 all four candidates are in the Smith set, SRB gives a, b2, c probability 1/3 and b1 probability 0, while b1 beats b2 by 2 to 1.
-- source:
--   G. Molnar, The Smith Random Ballot, arXiv:2612.13214 (2026), Appendix C, Example C.4

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

namespace Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem example_C_4 :
    let R : Profile (Fin 4) 3 := ![[0, 1, 2, 3], [2, 1, 3, 0], [3, 0, 1, 2]]
    IsFullSmith R Finset.univ ∧ srb R Finset.univ 0 = 1/3 ∧ srb R Finset.univ 1 = 0 ∧
      srb R Finset.univ 2 = 1/3 ∧ srb R Finset.univ 3 = 1/3 ∧
      support R 1 2 = 2 ∧ support R 2 1 = 1 := by sorry

end Molnar2026SmithRandomBallot
