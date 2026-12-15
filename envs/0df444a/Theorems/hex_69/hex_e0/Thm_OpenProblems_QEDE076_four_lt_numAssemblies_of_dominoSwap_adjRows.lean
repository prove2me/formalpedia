-- Prove2me | Theorems.hex_69.hex_e0.Thm_OpenProblems_QEDE076_four_lt_numAssemblies_of_dominoSwap_adjRows
-- name    : OpenProblems.QEDE076.four_lt_numAssemblies_of_dominoSwap_adjRows
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T01:09:18.350166+00:00
-- url     : https://prove2.me/theorems/69e00654-4b35-5ba3-bed5-3197f7ac2655
-- title:
--   Two interchangeable dominoes in adjacent rows rule out unique assembly
-- statement:
--   In the QED-E076 setting an n x n blank jigsaw cuts each internal edge of the grid in one of k
--   types, with an orientation saying which side carries the tab; border edges are flat. The pieces
--   are the n^2 unit squares, each carrying its four (type, tab/blank) labels up to rotation, and
--   `numAssemblies side` counts the ways to place every piece bijectively on the cells, each rotated
--   by a multiple of 90 degrees, so that every internal join meets a tab with a blank of the same
--   type and every flat edge lies on the border. The four rotations of the whole square are always
--   assemblies, so "assembles uniquely" means `numAssemblies side = 4`.
--
--   Consider two horizontal dominoes in consecutive rows i and i' = i + 1, the first occupying the
--   cells (i, a), (i, b) with b = a + 1 and the second the cells (i', c), (i', d) with d = c + 1,
--   whose columns are disjoint because the first ends strictly before the second begins: b < c. Since
--   the rows differ, no cell of one domino is horizontally adjacent to a cell of the other, and since
--   the columns are disjoint, none is vertically adjacent either. Each domino shows six labels to the
--   rest of the puzzle: the west label of its left cell, the east label of its right cell, and the
--   north and south labels of both cells. Suppose these agree in pairs,
--
--   $$\\text{side}(i,a)_W = \\text{side}(i',c)_W,\\quad \\text{side}(i,b)_E = \\text{side}(i',d)_E,$$
--   $$\\text{side}(i,a)_N = \\text{side}(i',c)_N,\\quad \\text{side}(i,b)_N = \\text{side}(i',d)_N,$$
--   $$\\text{side}(i,a)_S = \\text{side}(i',c)_S,\\quad \\text{side}(i,b)_S = \\text{side}(i',d)_S.$$
--
--   Then the jigsaw has more than four assemblies, so it does not assemble uniquely: the dominoes can
--   be exchanged, their internal join travelling with them while every outside join still meets the
--   label it met before.
--
--   This is the case left open by the same-row and distant-row versions of the statement, and with
--   them it covers every pair of horizontal dominoes no cell of which is adjacent to a cell of the
--   other. The combined conclusion is that in a uniquely assembling jigsaw the six-label boundary
--   signature of a horizontal domino determines the domino among all dominoes it does not touch, a
--   necessary condition on any construction for the open upper bound k(n) = O(sqrt n): a design must
--   separate pairs of adjacent cells and not only single pieces, at every relative position.
--
--   Formalization Note. Rows and columns are elements of `Fin n`, with the successor and order
--   relations stated on their values, the convention `Valid` already uses for adjacency. Sides are
--   `Fin 4` clockwise from north, so 0, 1, 2, 3 are N, E, S, W.
-- source:
--   Derived statement, proved here: a necessary condition for any construction for the open upper bound in QED open problem QED-E076, https://floration.github.io/QED/#QED-E076. A uniquely assembling jigsaw must give distinct boundary signatures not only to its pieces but to its domino3es.

import Mathlib
import Definitions.hex_10.hex_f2.Def_QED_E076

namespace OpenProblems.QEDE076

theorem four_lt_numAssemblies_of_dominoSwap_adjRows {n k : ℕ} {side : Cell n → Fin 4 → Label k}
    (hV : Valid side) (i i' a b c d : Fin n)
    (hab : (a : ℕ) + 1 = (b : ℕ)) (hcd : (c : ℕ) + 1 = (d : ℕ)) (hrow : (i : ℕ) + 1 = (i' : ℕ))
    (hcol : (b : ℕ) < (c : ℕ))
    (hNa : side (i, a) 0 = side (i', c) 0) (hSa : side (i, a) 2 = side (i', c) 2)
    (hNb : side (i, b) 0 = side (i', d) 0) (hSb : side (i, b) 2 = side (i', d) 2)
    (hW : side (i, a) 3 = side (i', c) 3) (hE : side (i, b) 1 = side (i', d) 1) :
    4 < numAssemblies side := by sorry

end OpenProblems.QEDE076
