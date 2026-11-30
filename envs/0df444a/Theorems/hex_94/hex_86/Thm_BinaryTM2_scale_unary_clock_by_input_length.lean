-- Prove2me | Theorems.hex_94.hex_86.Thm_BinaryTM2_scale_unary_clock_by_input_length
-- name    : BinaryTM2.scale_unary_clock_by_input_length
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-27T14:12:25.448746+00:00
-- url     : https://prove2.me/theorems/94867220-e853-4f6e-be5d-e8cc2d496622
-- title:
--   Constructing a polynomial clock in unary from a binary payload
-- statement:
--   For each fixed $k$, a single Boolean multistack machine maps $1^p 0 x$ to $1^{p|x|^k}0x$ for every prefix length and every payload (including the empty word), in at most $a(p+1)(|x|+1)^{k+1}$ steps.
-- source:
--   Time construction for the oracle composition in Koana and Kumabe, High-Multiplicity Bin Packing is FPT.

import Mathlib
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin

namespace BinaryTM2

theorem scale_unary_clock_by_input_length (k : ℕ) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (a : ℕ), ∀ p : ℕ, ∀ x : List Bool,
      HMBinPacking.OutputsWithin M (List.replicate p true ++ false::x)
        (List.replicate (p*x.length^k) true ++ false::x) (a*(p+1)*(x.length+1)^(k+1)) := by sorry

end BinaryTM2
