-- Prove2me | Theorems.hex_5a.hex_e2.Thm_Erdos488_not_statement
-- name    : Erdos488.not_statement
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:39:16.910286+00:00
-- url     : https://prove2.me/theorems/5ae235bd-f6ce-58f9-9154-d3f12f6e7e99
-- title:
--   Erdős Problem 488 has a negative answer
-- statement:
--   For a finite set $A$ of positive integers let $B$ be the set of positive integers divisible by some element of $A$, and $b(x) = |B \cap [1, x]|$. Erdős asked whether $b(m)/m < 2\, b(n)/n$ for all $m > n \ge \max A$. The answer is **no**: `Statement` (the formal-conjectures statement `erdos_488`) is false. The counterexample takes $A$ to be the 61-smooth numbers in a window $(T, 67T)$ for a suitable $T$.
--
--   _Role:_ the main theorem for Erdős Problem 488 (erdosproblems.com/488). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem488/Erdos488/Main.lean#L30-L78

import Mathlib
import Definitions.hex_0a.hex_e2.Def_E488_Main

open Finset
open scoped Classical
open Erdos488

theorem Erdos488.not_statement : ¬ Statement := by sorry
