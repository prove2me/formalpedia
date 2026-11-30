-- Prove2me | Theorems.hex_ae.hex_9a.Thm_BinaryTM2_run_with_unary_timeout
-- name    : BinaryTM2.run_with_unary_timeout
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-27T14:01:43.645795+00:00
-- url     : https://prove2.me/theorems/ae9a9f6d-ef64-5d64-af42-2df23d351c56
-- title:
--   A linear-overhead unary clock for any Boolean TM2 transducer
-- statement:
--   For every ordinary deterministic Boolean TM2 $P$, there is a total Boolean TM2 on inputs $1^n0x$ which runs in at most $a(n+|x|+1)$ steps. Its output agrees with every canonical output that $P$ reaches on $x$ within $n$ steps. On every input of this displayed form it produces a word and leaves the other stacks empty, including when $P$ continues past the cutoff or halts with auxiliary data present.
-- source:
--   Reusable clock for deterministic oracle-subroutine simulation, arising in the formalization of Koana and Kumabe, High-Multiplicity Bin Packing is FPT, proof of Theorem 1.

import Mathlib
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin
open HMBinPacking (OutputsWithin)

namespace BinaryTM2

theorem run_with_unary_timeout (P : Turing.TM2ComputableAux Bool Bool) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (a : ℕ) (out : ℕ → List Bool → List Bool),
      (∀ (n : ℕ) (x y : List Bool), OutputsWithin P x y n → out n x = y) ∧
      ∀ (n : ℕ) (x : List Bool),
        OutputsWithin M (List.replicate n true ++ false :: x) (out n x) (a * (n+x.length+1)) := by sorry

end BinaryTM2
