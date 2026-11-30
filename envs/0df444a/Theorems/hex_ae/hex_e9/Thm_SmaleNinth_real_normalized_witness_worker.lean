-- Prove2me | Theorems.hex_ae.hex_e9.Thm_SmaleNinth_real_normalized_witness_worker
-- name    : SmaleNinth.real_normalized_witness_worker
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T15:15:14.045327+00:00
-- url     : https://prove2.me/theorems/aee97182-a16a-4113-b68a-b38cc610bb42
-- title:
--   Find a normalized LP witness in the virtual RAM banks over the reals
-- statement:
--   A fixed-access LP worker finds a normalized primal slack witness or dual Farkas witness in the virtual odd/even banks within a dimension-polynomial clock. It preserves the original LP and produces the logical headers expected by the verified final circuits. The capacity and final address limit also allow publication within a dimension-polynomial clock.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Optimization/LinearProgramming/Recovery/PrincipalRuntime.lean

import Definitions.hex_68.hex_56.Def_OAILP_Recovery_FinalPrimalCode
import Definitions.hex_17.hex_5f.Def_OAILP_Recovery_SlackRAM
import Definitions.hex_c4.hex_b7.Def_OAILP_Specification
import Mathlib.Data.Real.Basic

open Matrix OAI.Optimization.LinearProgramming
open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
open OAI.Optimization.LinearProgramming.Recovery

theorem SmaleNinth.real_normalized_witness_worker :
    ∃ (f : Fragment) (C E : ℕ), f.FixedAccess ∧
      ∀ (m d : ℕ) (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ), 0 < m → 0 < d →
      ∃ (native caller : Memory ℝ) (raw atW cap limit : ℕ) (primal : Bool) (w : Fin (m+1) → ℝ),
        f.Run (fun _ : ℝ => True)
          (Odd.memory (start [] ([] : List ℝ)).memory (start [m,d] (lpInput A b)).memory)
          (polyBound C E (m+d)) (Odd.memory native caller) ∧
        Footprint (cap-1) (native.atPC 0) ∧ 2 ≤ cap ∧ (d+1)*m ≤ cap ∧
        SlackRAM.InputAt caller raw A b ∧ 7 ≤ raw ∧ raw+(m*d+m) ≤ atW ∧
        (∀ j, caller.index j ≤ limit) ∧
        caller.index 24 = raw ∧ caller.index 28 = m ∧ caller.index 29 = d ∧
        caller.index 60 = cap ∧ caller.index 212 = atW ∧ caller.index 156 = primal.toNat ∧
        (∀ j : Fin (m+1), caller.data (atW+j.val) = w j) ∧
        (if primal then ∃ x, Elimination.solve A (b-Fin.tail w) = some x ∧ Feasible A b x
          else Certificate A b (Fin.tail w) ∧ b ⬝ᵥ Fin.tail w = -1) ∧
        PrimalOutput.programTime m d cap limit + (5*m+25) ≤ polyBound C E (m+d) := by sorry
