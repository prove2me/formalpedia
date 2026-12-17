-- Prove2me | Theorems.hex_88.hex_0e.Thm_Sublemma_MO_mo_477118
-- name    : Sublemma.MO.mo_477118
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:00:57.70652+00:00
-- url     : https://prove2.me/theorems/880e6077-1b77-52d0-83a0-9b2c995fd855
-- title:
--   Two notions of power-associativity for loops
-- statement:
--   # Two notions of power-associativity for loops
--
--   Following Groupprops, a magma is called power-associative when every element x
--   has a sequence of positive powers x^1 = x, x^2, x^3, ... with x^m * x^n = x^(m+n)
--   for all positive m and n. For a loop (a magma with a two-sided identity in which
--   left and right division are always uniquely possible) the stronger notion asks
--   for a sequence indexed by all integers, with x^1 = x and x^m * x^n = x^(m+n) for
--   all integers m and n. A loop has two-sided inverses when every x has a unique y
--   with x * y = e = y * x.
--
--   Question 1 asks whether a loop that is power-associative as a magma is
--   automatically power-associative as a loop. Question 2 asks the same under the
--   extra hypothesis that the loop has two-sided inverses.
--
--   This file states the negative answer to Question 2: it is not true that every
--   loop with two-sided inverses which is power-associative as a magma is
--   power-associative as a loop. A counterexample to Question 2 is in particular a
--   loop that is power-associative as a magma but not as a loop, so this also gives
--   the negative answer to Question 1.
--
--   Source: https://mathoverflow.net/questions/477118
-- source:
--   https://mathoverflow.net/questions/477118

import Mathlib
import Definitions.hex_5c.hex_04.Def_Sublemma_Rem_mo_477118

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_477118 : ¬ (∀ (L : Type) [Mul L] [One L], IsLoop L → HasTwoSidedInverses L →
    MagmaPowAssoc L → LoopPowAssoc L) := by sorry
end Sublemma.MO
