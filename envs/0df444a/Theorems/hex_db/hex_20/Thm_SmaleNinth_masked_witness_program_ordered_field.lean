-- Prove2me | Theorems.hex_db.hex_20.Thm_SmaleNinth_masked_witness_program_ordered_field
-- name    : SmaleNinth.masked_witness_program_ordered_field
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T15:20:59.036301+00:00
-- url     : https://prove2.me/theorems/db2000e7-c904-5a18-989d-c1dc52102130
-- title:
--   Solve the normalized LP support equations on an ordinary real RAM
-- statement:
--   Given an equation matrix and an allowed support, the native witness program constructs the anchored equations and publishes their solver's vector in the ordinary scalar tape, over any ordered field and with its dimension-only polynomial clock.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Optimization/LinearProgramming/Recovery/WitnessProgram.lean

import Definitions.hex_a6.hex_cb.Def_OAILP_Recovery_WitnessProgramCode
import Definitions.hex_9a.hex_e7.Def_OAILP_Recovery_WitnessProgramData

open Matrix OAI.Optimization.LinearProgramming
open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.Recovery

theorem SmaleNinth.masked_witness_program_ordered_field {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {h n : ℕ} (E : Matrix (Fin h) (Fin n) K) (S : Finset (Fin n))
    (hn : 0 < n) (w : Fin n → K)
    (answer : Elimination.solve (WitnessProgram.system E S hn) (WitnessProgram.rhs h n) = some w) :
    ∃ k ≤ WitnessProgram.clockPolynomial.eval (h+n), ∃ tr : Fin (k+1) → State K,
      Trace WitnessProgram.program (start [h,n] (MaskedInput.bundle E S)) k tr ∧
      (tr (Fin.last k)).output = some 0 ∧ ∀ j : Fin n, (tr (Fin.last k)).data j.val = w j := by sorry
