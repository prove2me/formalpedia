-- Prove2me | Theorems.hex_98.hex_ce.Thm_PvsNP_PhysicalCountdown_decrement_clock
-- name    : PvsNP.PhysicalCountdown.decrement_clock
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T00:56:41.320147+00:00
-- url     : https://prove2.me/theorems/98cee255-9468-5899-a5c0-f7410c00d62a
-- title:
--   A physical decrement advances the input by twice the low-zero count plus one
-- statement:
--   Starting at the origin in search state, suppose the first j binary digits are zero and the next is one. After exactly 2j+1 transitions the input has advanced that many positions and the work head has returned to the origin. The low zeros are raised, the first one is cleared, the highest-one marker is moved down when necessary, and the machine exhausts precisely if the origin held the highest one.
-- source:
--   Local clock for scan-concurrent binary countdown.

import Definitions.hex_61.hex_7c.Def_PhysicalBinaryCountdownClock
import Mathlib.Logic.Function.Iterate
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
open PvsNP.PhysicalCountdown

theorem PvsNP.PhysicalCountdown.decrement_clock (tape : ℕ → Bool × Bool) (input j : ℕ) (highest : Bool)
    (zeroes : ∀ i < j, tape i = (false, false)) (first : tape j = (true, highest)) :
    let cleared := Function.update (raised tape j) j (false, false)
    tick^[2 * j + 1] ⟨0, input, tape, .seek⟩ =
      if j = 0 then
        ⟨0, input + (2 * j + 1), cleared, if highest then .done else .seek⟩
      else
        ⟨0, input + (2 * j + 1), markCell cleared (j - 1) highest, .seek⟩ := by sorry
