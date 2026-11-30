-- Prove2me | Theorems.hex_4b.hex_cf.Thm_HMBinPacking_clocked_oracle_simulation_on_encoded_instances
-- name    : HMBinPacking.clocked_oracle_simulation_on_encoded_instances
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-27T13:20:30.683989+00:00
-- url     : https://prove2.me/theorems/4bcf71ed-c3aa-4e63-8fa8-f95c54c1b371
-- title:
--   Clocked simulation of a separation subroutine on binary packing inputs
-- statement:
--   Fix any Boolean oracle machine $A$, ordinary Boolean TM2 subroutine $S$, and exponent $k$. A single ordinary TM2, on the binary code of any packing instance $I$, must simulate $A$ on its integer-feasibility header. It should answer each query by clocking $S$ on the concatenation of the instance and the query, agreeing with every answer returned before the cutoff. If $A$ halts within $t$ steps with query length at most $t$, the simulator outputs its first answer bit (false for empty output) within the stated polynomial overhead. The predicate on oracle answers applies to all words, including malformed queries.
-- source:
--   Machine implementation obligation for Koana and Kumabe, High-Multiplicity Bin Packing is FPT, proof of Theorem 1. The header and subroutine budgets specialize Lemmas 5 and 8 to the binary encoding.

import Mathlib
import Definitions.hex_04.hex_93.Def_HMBinPacking_ILP
import Definitions.hex_85.hex_e4.Def_HMBinPacking_Encoding
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin
import Definitions.hex_45.hex_18.Def_HMBinPacking_OracleMachine
open ExponomialAssortment.FPTAS (encodeNat encodeRat)

namespace HMBinPacking

theorem clocked_oracle_simulation_on_encoded_instances (A : OracleMachine) (S : Turing.TM2ComputableAux Bool Bool) (k : ℕ) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (p : ℕ), ∀ I : Instance,
      let L := inputLength I
      let σ := D I + 2 * L + 7
      let cost := fun n : ℕ => 2 ^ (k * I.d ^ 3) * (L + n) ^ k
      ∃ O : List Bool → List Bool,
        (∀ q out, OutputsWithin S (encodeInstance I ++ q) out (cost q.length) → O q = out) ∧
        ∀ (w : List Bool) (t : ℕ),
          ORunsWithin A O (encodeNat (D I) ++ encodeRat (2 ^ L : ℚ) ++ encodeNat σ) w t t →
          OutputsWithin M (encodeInstance I) [w.headD false]
            ((t + 1) * (cost t + L + t + σ + 1) ^ p) := by sorry

end HMBinPacking
