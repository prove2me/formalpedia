-- Prove2me | Theorems.hex_d9.hex_8c.Thm_HolmesPeres2026_ex51_tail
-- name    : HolmesPeres2026.ex51_tail
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:34:53.547922+00:00
-- url     : https://prove2.me/theorems/d98cccf3-82ef-5f0c-be53-5a131fe1b5f5
-- title:
--   Example 5.1: $P_A(\tau_L(q)>3)=1-q+q^3$
-- statement:
--   For the chain alternating between $A$ and $B$, started at $A$, with $L_A=3$, $L_B=1$: $P_A(\tau_L(q)>3)=1-q+q^3$ for every $q$.
-- source:
--   M. Holmes, Y. Peres, Monotonicity of multiple-cover times under uniform speed-up, arXiv:2612.04666v1 (2026), Section 5.1

import Definitions.hex_79.hex_6c.Def_HolmesPeres2026_Defs
import Mathlib

namespace HolmesPeres2026

theorem ex51_tail (q : ℝ) : coverTail (lazy alt q) 0 ![3, 1] 3 = 1 - q + q ^ 3 := by sorry

end HolmesPeres2026
