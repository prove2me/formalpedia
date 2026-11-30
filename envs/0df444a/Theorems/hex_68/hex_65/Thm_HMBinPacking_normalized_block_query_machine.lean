-- Prove2me | Theorems.hex_68.hex_65.Thm_HMBinPacking_normalized_block_query_machine
-- name    : HMBinPacking.normalized_block_query_machine
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-27T15:05:18.318912+00:00
-- url     : https://prove2.me/theorems/6865393e-8f69-49b9-940d-92a774e34c57
-- title:
--   Uniform polynomial-time TM2 for normalizing a rational cone block
-- statement:
--   One ordinary Boolean stack Turing machine maps the encoded positive height followed by the directly concatenated coordinates of an arbitrary rational vector z to the vector z/h, with a polynomial number of steps in the combined input bit length. The machine is independent of the dimension, the height, and the denominators.
-- source:
--   High-Multiplicity Bin Packing is FPT, proof of Lemma 8, positive-height cone case.

import Mathlib
import Definitions.hex_85.hex_e4.Def_HMBinPacking_Encoding
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin

open ExponomialAssortment.FPTAS (encodeRat)

namespace HMBinPacking

theorem normalized_block_query_machine :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ),
      ∀ (n : ℕ) (h : ℚ), 0 < h → ∀ z : Fin n → ℚ,
        HMBinPacking.OutputsWithin M (encodeRat h ++ HMBinPacking.encVec z)
          (HMBinPacking.encVec (fun i => z i / h))
          (p.eval (encodeRat h ++ HMBinPacking.encVec z).length + 1) := by sorry

end HMBinPacking
