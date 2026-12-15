-- Prove2me | Theorems.hex_9f.hex_f5.Thm_ElliottHalberstam_primeCounting_ge
-- name    : ElliottHalberstam.primeCounting_ge
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:22:36.846102+00:00
-- url     : https://prove2.me/theorems/9ff592a2-dc02-54d5-b819-9bfb4d580a3c
-- title:
--   Chebyshev's lower bound π(n) ≥ n / (2 log n) for n ≥ 18
-- statement:
--   Chebyshev's lower bound in a convenient form: `π(n) ≥ n / (2 log n)` for `n ≥ 18`.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/Endpoint.lean#L101-L119

import Mathlib
import Definitions.hex_c9.hex_52.Def_EH_Endpoint

open Finset Real
open ElliottHalberstam

theorem ElliottHalberstam.primeCounting_ge {n : ℕ} (hn : 18 ≤ n) :
    (n : ℝ) / (2 * Real.log n) ≤ Nat.primeCounting n := by sorry
