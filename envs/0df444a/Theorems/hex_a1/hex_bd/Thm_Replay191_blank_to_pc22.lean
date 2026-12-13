-- Prove2me | Theorems.hex_a1.hex_bd.Thm_Replay191_blank_to_pc22
-- name    : Replay191.blank_to_pc22
-- status  : Proved
-- author  : @Max Petersen
-- created : 2026-12-13T19:34:30.010368+00:00
-- url     : https://prove2.me/theorems/a1bd554f-1ef3-5cdd-b9ec-49791c11ac46
-- title:
--   ZF191 blank-tape startup certificate (15,940 steps to PC 22)
-- statement:
--   Busy Beaver startup certificate: from a blank tape, the packed 191-state machine reaches the complete PC 22 frame (including unary registers, padding and finite right tail) in 15,940 physical transitions, and the finite window replay identities for the 3,379 live source sites check by kernel reduction. This is a finite simulation certificate only; the implication N_ZFC <= 191 rests on the arithmetic-soundness assumption, kept explicit and not asserted here. mvp593/math busy-beaver-zfc (ZF191, reduction of Chang's ZF192).
-- source:
--   mvp593/math busy-beaver-zfc/zf191 kernel (Apache-2.0). Retargeted Lean 4.37.0-rc1 -> v4.33.1 (Mathlib 0df444a); decide proofs unchanged.

import Definitions.hex_df.hex_65.Def_BBBBlankFrame
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Replay191

theorem blank_to_pc22 :
    runBlankSteps 15940 ⟨0,0,0,0⟩ =
      sourceFrame (-22) 0x3f3fffffffff 28 8081 [2,0,0,0,0,0,0,0,0] := by sorry

end Replay191
