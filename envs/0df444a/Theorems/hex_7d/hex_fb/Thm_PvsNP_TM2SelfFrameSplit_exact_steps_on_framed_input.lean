-- Prove2me | Theorems.hex_7d.hex_fb.Thm_PvsNP_TM2SelfFrameSplit_exact_steps_on_framed_input
-- name    : PvsNP.TM2SelfFrameSplit.exact_steps_on_framed_input
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T07:58:47.726272+00:00
-- url     : https://prove2.me/theorems/7dfb4052-c6bf-5195-a689-d25a8d740865
-- title:
--   An exact finite stack-machine split of a framed code from its raw suffix
-- statement:
--   On an input consisting of a framed Boolean code followed by an arbitrary raw suffix, the explicit finite stack machine makes exactly three times the code length plus two successful steps before halting. It leaves the code in its original order on its distinct code stack, leaves the suffix on the original input stack, clears the reversal buffer and records success. The exact clock is independent of the suffix length.
-- source:
--   Boolean framing and the native input prefix construction, https://prove2.me/theorems/5067701f-c469-59d6-b390-9ddae6916383 .

import Definitions.hex_38.hex_0c.Def_PvsNP_TM2SelfFrameSplit

set_option autoImplicit false

open Turing Turing.MultiTapeTM PvsNP.TM2SelfFrameSplit

theorem PvsNP.TM2SelfFrameSplit.exact_steps_on_framed_input (code raw : List Bool) :
    (fun state : Option Config => state.bind machine.step)^[3*code.length+2]
      (some (initList machine (frame code ++ raw))) = some (ready code raw) ∧
    (ready code raw).stk .code = code ∧
    (ready code raw).stk .raw = raw ∧
    (ready code raw).stk .reversed = [] ∧
    (ready code raw).var = some true ∧
    machine.step (ready code raw) = none := by sorry
