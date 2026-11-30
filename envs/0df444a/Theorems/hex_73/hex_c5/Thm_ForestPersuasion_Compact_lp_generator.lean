-- Prove2me | Theorems.hex_73.hex_c5.Thm_ForestPersuasion_Compact_lp_generator
-- name    : ForestPersuasion.Compact.lp_generator
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:16:58.644239+00:00
-- url     : https://prove2.me/theorems/73c51f57-fe7b-53cc-8405-4849418c04c1
-- title:
--   The encoded compact LP is computable in polynomial time
-- statement:
--   There is a function $F$ from bit strings to lists of natural numbers, computable by a multi-tape Turing machine in polynomial time (input encoded as the bit string itself, output as a list of binary naturals in the Complexitylib list encoding), such that for every valid instance $I$,
--
--   $$F(\mathrm{enc}(I))=\mathrm{lpWord}(I),$$
--
--   where $\mathrm{enc}(I)$ is the self-delimiting binary encoding of the instance and $\mathrm{lpWord}(I)$ is the integer compact LP of `ForestPersuasion_Compact_LP` in the sign/magnitude/denominator format of the exact rational LP solver.
--
--   The program has polynomially many rows and columns in the number of receivers, and its entries are integer polynomial expressions in the numerators and denominators of the input rationals, so they have polynomial bit length.
-- source:
--   Zabarnyi, Designing Information in a Forest: Algorithmic Aspects, STOC 2027 submission #271, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/271.pdf, Theorem 9, p. 11 (weakly polynomial-time algorithm); compact reformulation of LP (2)

import Definitions.hex_61.hex_70.Def_ForestPersuasion_Compact_LP
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_e6.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Bits

namespace ForestPersuasion.Compact
open ForestPersuasion.Symmetric Turing.MultiTapeTM

/-- The encoded compact LP is computable in polynomial time from the binary instance encoding. -/
theorem lp_generator :
    ∃ F : List Bool → List ℕ, ComputableInPolyTime F encBits (encList encNat) ∧
      ∀ I : Instance, F (encodeInstance I) = lpWord I.val := by
  sorry

end ForestPersuasion.Compact
