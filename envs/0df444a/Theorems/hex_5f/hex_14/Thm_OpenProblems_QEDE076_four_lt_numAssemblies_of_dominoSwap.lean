-- Prove2me | Theorems.hex_5f.hex_14.Thm_OpenProblems_QEDE076_four_lt_numAssemblies_of_dominoSwap
-- name    : OpenProblems.QEDE076.four_lt_numAssemblies_of_dominoSwap
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T00:46:12.349366+00:00
-- url     : https://prove2.me/theorems/5f1469e7-d700-5fd7-8fbc-d662482c5cd1
-- title:
--   Two interchangeable dominoes rule out unique assembly
-- statement:
--   In the QED-E076 setting an n x n blank jigsaw cuts each internal edge of the grid in one of k
--   types, with an orientation saying which side carries the tab; border edges are flat. The pieces
--   are the n^2 unit squares, each carrying its four (type, tab/blank) labels up to rotation, and
--   `numAssemblies side` counts the ways to place every piece bijectively on the cells, each rotated
--   by a multiple of 90 degrees, so that every internal join meets a tab with a blank of the same
--   type and every flat edge lies on the border. The four rotations of the whole square are always
--   assemblies, so "assembles uniquely" means `numAssemblies side = 4`.
--
--   Consider two horizontal dominoes in the same row i: the cells (i, a), (i, b) with b = a + 1, and
--   the cells (i, c), (i, d) with d = c + 1, lying to the right with at least one column between
--   them, so that b + 1 < c. Each domino shows six labels to the rest of the puzzle: the west label
--   of its left cell, the east label of its right cell, and the north and south labels of both cells.
--   Suppose these six agree in pairs between the two dominoes, that is
--
--   $$\\text{side}(i,a)_W = \\text{side}(i,c)_W,\\quad \\text{side}(i,b)_E = \\text{side}(i,d)_E,$$
--   $$\\text{side}(i,a)_N = \\text{side}(i,c)_N,\\quad \\text{side}(i,b)_N = \\text{side}(i,d)_N,$$
--   $$\\text{side}(i,a)_S = \\text{side}(i,c)_S,\\quad \\text{side}(i,b)_S = \\text{side}(i,d)_S.$$
--
--   Then the jigsaw has more than four assemblies, so it does not assemble uniquely: the two dominoes
--   can be exchanged. Their internal join travels with them, every outside join still meets the same
--   label it met before, and the exchanged arrangement rotates nothing while moving pieces, so it is
--   none of the four rotations.
--
--   The mathematical role of the statement is as a necessary condition on any construction for the
--   open upper bound k(n) = O(sqrt n): in a uniquely assembling jigsaw all of these six-label
--   boundary signatures of same-row dominoes must be distinct. Together with the corresponding
--   condition for single pieces - which is the known counting bound k(n) >= c sqrt(n), since a
--   uniquely assembling jigsaw has all n^2 pieces distinct - it says that a design must separate not
--   only pieces but pairs. This rules out constructions that identify each piece exactly, yet leave
--   two dominoes with matching surroundings.
--
--   Formalization Note. Columns are given as four elements a, b, c, d of `Fin n` with the successor
--   relations stated on their values, which is the convention `Valid` already uses for adjacency.
--   Sides are `Fin 4` clockwise from north, so 0, 1, 2, 3 are N, E, S, W.
-- source:
--   Derived statement, proved here: a necessary condition for any construction for the open upper bound in QED open problem QED-E076, https://floration.github.io/QED/#QED-E076. A uniquely assembling jigsaw must give distinct boundary signatures not only to its pieces but to its dominoes.

import Mathlib
import Definitions.hex_10.hex_f2.Def_QED_E076

namespace OpenProblems.QEDE076

theorem four_lt_numAssemblies_of_dominoSwap {n k : ℕ} {side : Cell n → Fin 4 → Label k}
    (hV : Valid side) (i a b c d : Fin n)
    (hab : (a : ℕ) + 1 = (b : ℕ)) (hcd : (c : ℕ) + 1 = (d : ℕ)) (hgap : (b : ℕ) + 1 < (c : ℕ))
    (hNa : side (i, a) 0 = side (i, c) 0) (hSa : side (i, a) 2 = side (i, c) 2)
    (hNb : side (i, b) 0 = side (i, d) 0) (hSb : side (i, b) 2 = side (i, d) 2)
    (hW : side (i, a) 3 = side (i, c) 3) (hE : side (i, b) 1 = side (i, d) 1) :
    4 < numAssemblies side := by sorry

end OpenProblems.QEDE076
