-- Prove2me | Theorems.hex_4d.hex_08.Thm_Sublemma_OEIS_oeis_a281214
-- name    : Sublemma.OEIS.oeis_a281214
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:08.79679+00:00
-- url     : https://prove2.me/theorems/4d08b018-288a-5ab9-98ba-fd7f81cf3ae1
-- title:
--   OEIS A281214: Barker's conjectures for the left x-axis of the two-dimensional Rule 342 in binary
-- statement:
--   # OEIS A281214: Barker's conjectures for the left x-axis of the two-dimensional Rule 342 in binary
--
--   Source: https://oeis.org/A281214 (OEIS Foundation, CC BY-SA 4.0).
--   Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @jleguina.
--
--   Entry A281214 (Robert Price, Jan 17 2017), offset 0: Binary representation of the x-axis, from the
--   left edge to the origin, of the n-th stage of growth of the two-dimensional cellular automaton
--   defined by Rule 342, based on the 5-celled von Neumann neighborhood. Comment: Initialized with a
--   single black (ON) cell at stage zero.
--   Formula section:
--   Conjectures from Colin Barker, Jan 18 2017:
--   a(n) = 100*a(n-2) + a(n-4) - 100*a(n-6) for n>5.
--   G.f.: (1 + 11*x + 10*x^3) / ((1 - x)*(1 + x)*(1 - 10*x)*(1 + 10*x)*(1 + x^2)).
--
--   Formalization notes:
--   * Rule numbering: Wolfram's outer totalistic code for the 5-cell von Neumann neighborhood, as in
--     the entry's program (CAStep with the kernel {{0,2,0},{2,1,2},{0,2,0}}): the new state of a cell
--     is bit c + 2s of the rule number, where c is its own state (1 for ON) and s the number of ON
--     cells among its four orthogonal neighbors.
--   * Initial condition: at stage 0 the origin is ON and every other cell of the plane Z^2 is OFF;
--     each stage applies the rule to every cell (Rule 342 keeps an OFF cell with no ON neighbor OFF,
--     so the background stays OFF). The entry's program runs on a finite torus of side 2*128+1, which
--     agrees with the plane for the stages listed.
--   * Counting convention: as the name and the program say (FromDigits in base 10 of the middle row
--     from the left edge to the center), a(n) writes the cells (-n,0), ..., (0,0) of stage n as
--     binary digits, the left edge first, and reads them in base 10.
--   * The statement is the conjunction of both conjectures. The recurrence is stated in the integers,
--     and the generating function A(x) = Sum_{n >= 0} a(n) x^n = N/D is stated as A * D = N in the
--     formal power series ring over the integers, which is equivalent because D has constant term 1.
--   * Controls from the entry, proved in the proof file: a(0..9) = 1, 11, 100, 1110, 10001, 111011,
--     1000100, 11101110, 100010001, 1110111011.
-- source:
--   https://oeis.org/A281214 (OEIS Foundation, CC BY-SA 4.0).

import Mathlib
import Definitions.hex_a0.hex_df.Def_Sublemma_Rem_oeis_a281214

set_option autoImplicit false

open Problem
open PowerSeries

namespace Sublemma.OEIS
theorem oeis_a281214 :
    (∀ n : ℕ, 5 < n → (a n : ℤ) = 100 * a (n - 2) + a (n - 4) - 100 * a (n - 6)) ∧
    mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + X ^ 2)) =
      1 + 11 * X + 10 * X ^ 3 := by sorry
end Sublemma.OEIS
