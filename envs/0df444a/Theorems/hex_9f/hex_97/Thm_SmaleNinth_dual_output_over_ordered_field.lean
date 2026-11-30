-- Prove2me | Theorems.hex_9f.hex_97.Thm_SmaleNinth_dual_output_over_ordered_field
-- name    : SmaleNinth.dual_output_over_ordered_field
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T10:24:07.571421+00:00
-- url     : https://prove2.me/theorems/9f974aa6-853d-42f7-9478-d6fd29c50a9d
-- title:
--   The dual LP output routine over ordered fields
-- statement:
--   The existing dual-output fragment of the linear programming RAM runs over any ordered field. A stored vector of length $m+1$ starts at address $a$, with $m>0$ and $m≤a$. The program copies coordinates $1$ through $m$ into output cells $0$ through $m-1$, sets output registers $16$ and $17$ to $1$ and $0$, and uses the same linear clock as the rational implementation. Any scalar invariant satisfied by both input banks is preserved throughout the execution.
-- source:
--   https://github.com/openai/math/blob/main/lean/OAI/Optimization/LinearProgramming/Recovery/FinalDual.lean

import Definitions.hex_f0.hex_a9.Def_OAILP_Recovery_FinalDual

open OAI.Optimization.LinearProgramming
open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable

theorem SmaleNinth.dual_output_over_ordered_field {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m : ℕ} (native caller : Memory K) (w : Fin (m + 1) → K)
    (atW : ℕ) (P : K → Prop) (rows : caller.index 28 = m) (src : caller.index 212 = atW)
    (high : m ≤ atW) (hm : 0 < m)
    (actual : ∀ j : Fin (m + 1), caller.data (atW + j.val) = w j)
    (hs : native.AllData P) (hc : caller.AllData P) :
    ∃ z, Recovery.DualOutput.program.Run P (Odd.memory native caller) (8 + Recovery.Publish.oddTime m) z ∧
      (∀ i : Fin m, z.data i.val = (Fin.tail w) i) ∧ z.index 16 = 1 ∧ z.index 17 = 0 := by sorry
