-- Prove2me | Theorems.hex_7f.hex_be.Thm_HMBinPacking_prepare_clocked_oracle_input
-- name    : HMBinPacking.prepare_clocked_oracle_input
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-27T14:12:27.450525+00:00
-- url     : https://prove2.me/theorems/7fbeec28-fbdf-5adc-9b08-6665072656e1
-- title:
--   Constructing the input of the clocked bin-packing oracle simulation
-- statement:
--   On the binary code of a bin-packing instance $I$, compute the self-delimited context for oracle calls and the header for the integer-feasibility algorithm. With $F=2^{k d^3}$, the time bound is polynomial in $F$, the flat dimension and the input length, for each fixed $k$.
-- source:
--   Input preparation for High-Multiplicity Bin Packing is FPT, Theorem 1.

import Mathlib
import Definitions.hex_04.hex_93.Def_HMBinPacking_ILP
import Definitions.hex_85.hex_e4.Def_HMBinPacking_Encoding
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin
open ExponomialAssortment.FPTAS (encodeNat encodeRat)

namespace HMBinPacking

theorem prepare_clocked_oracle_input (k : ℕ) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (a b : ℕ), ∀ I : Instance,
      let x := encodeInstance I
      let L := inputLength I
      let F := 2 ^ (k * I.d ^ 3)
      let s := List.replicate F true ++ false::x
      let σ := D I + 2*L + 7
      let h := encodeNat (D I) ++ encodeRat (2^L : ℚ) ++ encodeNat σ
      OutputsWithin M x (s.flatMap (fun z => [true,z]) ++ false::h) (a*(F+σ+L+1)^b) := by sorry

end HMBinPacking
