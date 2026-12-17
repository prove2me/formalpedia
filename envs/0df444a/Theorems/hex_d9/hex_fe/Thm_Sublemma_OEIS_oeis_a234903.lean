-- Prove2me | Theorems.hex_d9.hex_fe.Thm_Sublemma_OEIS_oeis_a234903
-- name    : Sublemma.OEIS.oeis_a234903
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:18.026879+00:00
-- url     : https://prove2.me/theorems/d9fe180e-6fdf-53ce-af78-a90156f3f9fe
-- title:
--   OEIS A234903: the length after n rotations of the curve of half circles on the center points 1, 3, 2 has Stephan's co...
-- statement:
--   # OEIS A234903: the length after n rotations of the curve of half circles on the center points 1, 3, 2 has Stephan's conjectured g.f.
--
--   Source: https://oeis.org/A234903 (OEIS Foundation, CC BY-SA 4.0).
--   Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.
--
--   Entry: A234903: a(n)*Pi is the total length of irregular spiral (center points: 1, 3, 2) after n rotations.
--   The conjecture, as the entry gives it:
--     G.f.: x*(4*x^4 + 7*x^3 + 2*x^2 + 7*x + 4)/((1-x)(1-x^5)) (conjectured).
--
--   Definition (comment of the entry): "Let points 1, 3 & 2 be placed on a straight line at intervals
--   of 1 unit. At point 1 make a half unit circle, then at point 2 make another half circle, and
--   maintain continuity of circumferences. Continue using this procedure at points 3, 1, 2, and so
--   on. The form of spiral is a non-expanded loop."
--
--   Formalization notes:
--   * The line is the integer line. The points are placed from left to right in the order 1, 3, 2:
--     point 1 at coordinate 1, point 3 at coordinate 2, point 2 at coordinate 3 (`place`). The half
--     circles are numbered k = 0, 1, 2, ...; half circle k is centered at point (k mod 3) + 1, that
--     is, at points 1, 2, 3, 1, 2, 3, ... (`ctr`).
--   * A half circle centered on the line begins and ends on the line, and its end is the mirror image
--     of its beginning in its center. The curve is continuous, so each half circle begins where the
--     one before it ends: `start c s (k + 1) = 2 * c k - start c s k`. The radius of half circle k is
--     the distance from its beginning to its center, and its length is radius * Pi.
--   * The first half circle is a half unit circle at point 1 (coordinate 1), so it begins at
--     coordinate 2 or at coordinate 0. The entry does not say which; its terms do. Beginning at 2
--     (and ending at 0) gives the radii 1, 3, 4, 3, 1, 0, repeating with period 6, and the listed
--     terms. Beginning at 0 gives the radii 1, 1, 2, 1, 1, 2, ... and the sums 2, 5, 8, ..., not
--     the listed terms. So the first half circle begins at coordinate 2. (Placing the points from
--     right to left instead gives the mirror image of the same curves, with the same lengths.)
--   * Rotations. Every sixth half circle of this curve begins at its own center: its radius is 0 and
--     it is a single point. One rotation is two consecutive half circles of nonzero radius, and a(n)
--     is the sum of the radii of the first 2n half circles of nonzero radius; a half circle of radius
--     0 adds nothing to the length. This is the rule of the program in the sister entries A236326 and
--     A236327 (same author, same construction with 5 points), which counts a half circle only when its
--     radius is positive and prints the running sum at every second counted one. The data of this
--     entry force it too: with the half circles of radius 0 counted as well, the sums would be 4, 11,
--     12, 16, 23, ..., not the listed 4, 11, 13, 20, 24, ... The program of this entry itself is a
--     table of differences (a(1) = 4 and a(n+1) = a(n) + d with d = 7, 2, 7, 4, 4, repeating); the
--     definition below gives exactly these values, and the proof file proves that it satisfies the
--     program's rule for every n.
--     `nz i` is the number of the i-th half circle of nonzero radius (i = 0, 1, 2, ...; `Nat.nth`
--     counts from 0; there are infinitely many such half circles). Offset 1; `a 0` is the empty sum 0
--     and is not a term. The definition gives the listed terms 4, 11, 13, 20, 24, 28, 35, 37, ... (all
--     68 listed terms were checked by computation).
--   * The g.f. is stated with the denominator cleared, as an identity of formal power series over the
--     rationals for the series of a(n) x^n over n >= 1 (coefficient 0 at x^0):
--     (sum_{n >= 1} a(n) X^n) * ((1 - X) * (1 - X^5)) = X * (4*X^4 + 7*X^3 + 2*X^2 + 7*X + 4).
--   * The proof file proves the first listed terms a(1..12) = 4, 11, 13, 20, 24, 28, 35, 37, 44, 48,
--     52, 59 from the definition as controls.
-- source:
--   https://oeis.org/A234903 (OEIS Foundation, CC BY-SA 4.0).

import Mathlib
import Definitions.hex_ee.hex_ac.Def_Sublemma_Rem_oeis_a234903

set_option autoImplicit false

open Problem
open PowerSeries

namespace Sublemma.OEIS
theorem oeis_a234903 :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((1 - X) * (1 - X ^ 5)) =
      X * (4 * X ^ 4 + 7 * X ^ 3 + 2 * X ^ 2 + 7 * X + 4) := by sorry
end Sublemma.OEIS
