-- Prove2me | Theorems.hex_ce.hex_44.Thm_SmaleNinth_masked_input_ordered_field
-- name    : SmaleNinth.masked_input_ordered_field
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T15:13:52.472772+00:00
-- url     : https://prove2.me/theorems/ce4400d3-c189-5afe-a026-48084d58c4ba
-- title:
--   Prepare the masked subspace equations over ordered fields
-- statement:
--   The support-query preprocessor takes an equation matrix and a zero-one support mask on the ordinary tape. It produces the masked equations and the exact headers needed by the subsequent elimination, over any ordered field within the original dimension-dependent clock.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Optimization/LinearProgramming/Recovery/MaskedProgram.lean

import Definitions.hex_ba.hex_1f.Def_OAILP_Recovery_MaskedProgramCode
import Definitions.hex_c2.hex_3b.Def_OAILP_Recovery_MaskedLayout

open Matrix OAI.Optimization.LinearProgramming
open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.Geometry
open OAI.Optimization.LinearProgramming.Recovery

theorem SmaleNinth.masked_input_ordered_field {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {h n : ℕ} (E : Matrix (Fin h) (Fin n) K) (S : Finset (Fin n))
    (P : K → Prop) (zero : P 0) (one : P 1) (input : ∀ j : ℕ, P ((MaskedInput.bundle E S)[j]?.getD 0)) :
    ∃ t k, k ≤ MaskedInput.programTime h n ∧
      Block.Eval (Memory.AllData P) MaskedInput.program (start [h,n] (MaskedInput.bundle E S)).memory k t ∧
      PairBuilder.InputRegs (MaskedInput.pairLayout h n) t ∧
      uniformRect (h+n) n (MaskedInput.base h n) t = maskedEquations E S := by sorry
