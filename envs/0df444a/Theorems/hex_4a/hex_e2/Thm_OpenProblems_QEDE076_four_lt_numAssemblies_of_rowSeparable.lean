-- Prove2me | Theorems.hex_4a.hex_e2.Thm_OpenProblems_QEDE076_four_lt_numAssemblies_of_rowSeparable
-- name    : OpenProblems.QEDE076.four_lt_numAssemblies_of_rowSeparable
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T00:32:19.267146+00:00
-- url     : https://prove2.me/theorems/4ae2e416-ff71-586b-baf3-ee9fc945cf9f
-- title:
--   No row-separable jigsaw assembles uniquely
-- statement:
--   In the QED-E076 setting an n x n blank jigsaw cuts each internal edge of the grid in one of k
--   types, with an orientation saying which side carries the tab; border edges are flat. The pieces
--   are the n^2 unit squares, each carrying its four (type, tab/blank) labels up to rotation, and
--   `numAssemblies side` counts the ways to place every piece bijectively on the cells, each rotated
--   by a multiple of 90 degrees, so that every internal join meets a tab with a blank of the same
--   type and every flat edge lies on the border. The four rotations of the whole square are always
--   assemblies, so "assembles uniquely" means `numAssemblies side = 4`.
--
--   Call a jigsaw row-separable when the cut on each horizontal (east-west) edge depends only on the
--   row that edge lies in: there are F and G with `side (i, j) 1 = F i` for every cell whose east
--   side is internal, and `side (i, j) 3 = G i` for every cell whose west side is internal.
--   Equivalently, the east-west cuts carry no information about the column.
--
--   This theorem says that for n at least 5 every valid row-separable jigsaw has more than four
--   assemblies, so it never assembles uniquely. Whole columns become interchangeable: exchanging
--   columns 1 and 3 keeps every join matched, because the vertical joins inside those columns travel
--   with the pieces, while at the four seams the horizontal labels agree by row-separability. The
--   exchanged arrangement is a fifth assembly, since it rotates nothing yet moves pieces, so it is
--   none of the four rotations.
--
--   The point of the statement is that it rules out the separable family of designs - horizontal
--   edge types a function of the row, vertical edge types a function of the column - which is the
--   first thing one tries for the open upper bound k(n) = O(sqrt n), because it already makes all
--   n^2 pieces distinct using only about sqrt n types. Distinct pieces are therefore not close to
--   sufficient for unique assembly. This is a no-go result about one family of constructions; it
--   does not resolve whether k(n) = O(sqrt n).
-- source:
--   Derived statement, proved here: a no-go result for the separable family of designs in QED open problem QED-E076, https://floration.github.io/QED/#QED-E076. Distinct pieces do not come close to forcing unique assembly, since whole columns stay interchangeable.

import Mathlib
import Definitions.hex_10.hex_f2.Def_QED_E076

namespace OpenProblems.QEDE076

theorem four_lt_numAssemblies_of_rowSeparable {n k : ℕ} (hn : 5 ≤ n)
    {side : Cell n → Fin 4 → Label k} (hV : Valid side) (F G : Fin n → Label k)
    (hEsep : ∀ i j : Fin n, (j : ℕ) + 1 < n → side (i, j) 1 = F i)
    (hWsep : ∀ i j : Fin n, 0 < (j : ℕ) → side (i, j) 3 = G i) :
    4 < numAssemblies side := by sorry

end OpenProblems.QEDE076
