-- Prove2me | Theorems.hex_9d.hex_1d.Thm_BinaryTM2_encode_two_pow_length
-- name    : BinaryTM2.encode_two_pow_length
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-27T13:25:39.677574+00:00
-- url     : https://prove2.me/theorems/9d1d40e7-c927-4188-b689-e2e50008e930
-- title:
--   A Boolean TM2 writes the rational code of $2^L$ in linear time
-- statement:
--   There is a single finite Boolean multi-stack Turing machine which, on every input word of length $L$, outputs the canonical self-delimiting rational encoding of $2^L$ in at most $2L+3$ TM2 steps. The encoding uses a sign bit and self-delimiting binary numerator and denominator. This construction depends only on the length and also handles the empty word.
-- source:
--   Binary input preprocessing for the integer-feasibility radius in Koana and Kumabe, High-Multiplicity Bin Packing is FPT, application of Lemma 5 in the proof of Theorem 1. Standalone construction using the ExponomialAssortment.FPTAS encoding.

import Mathlib
import Definitions.hex_25.hex_73.Def_ExponomialAssortment_FPTAS_Machine
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin
open HMBinPacking (OutputsWithin)
open ExponomialAssortment.FPTAS (encodeRat)

namespace BinaryTM2

theorem encode_two_pow_length :
    ∃ M : Turing.TM2ComputableAux Bool Bool, ∀ input : List Bool,
      OutputsWithin M input (encodeRat (2 ^ input.length : ℚ)) (2 * input.length + 3) := by sorry

end BinaryTM2
