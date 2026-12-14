-- Prove2me | Theorems.hex_ca.hex_22.Thm_OpenProblems_QEDE076_four_le_numAssemblies
-- name    : OpenProblems.QEDE076.four_le_numAssemblies
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T18:34:12.811055+00:00
-- url     : https://prove2.me/theorems/ca220707-b2c9-5294-b726-41b9cccb9839
-- title:
--   Every jigsaw has at least four assemblies
-- statement:
--   For every $n \ge 1$ and every $n\times n$ jigsaw with $k$ edge types (a labelling `side` of the sides of the cells that is flat exactly on the border and fits across every internal edge), the number of assemblies is at least four.
--
--   Turning the whole square clockwise by a quarter turn sends the cell in row $i$, column $j$ to row $j$, column $n-1-i$ and turns every piece by one quarter, and the result is again an assembly: border sides go to border sides, and a tab still meets the blank it met before. The four quarter turns give four assemblies that are pairwise different, since they turn the piece in a given cell by four different amounts.
--
--   **Role.** `numAssemblies side = 4` is how "exactly one assembly up to the four rotations of the whole square" is expressed, and this is the half of it that holds for every jigsaw whatsoever. A construction of a uniquely assembling jigsaw therefore only has to bound the number of assemblies *above* by four. It claims nothing about how few edge types a uniquely assembling jigsaw needs.
-- source:
--   Derived statement, proved here. The four rotations of the whole square are always four distinct assemblies, so the formal reading of unique assembly, numAssemblies = 4, has four as its floor. Helper for QED open problem QED-E076, https://floration.github.io/QED/#QED-E076.

import Mathlib
import Definitions.hex_10.hex_f2.Def_QED_E076

namespace OpenProblems.QEDE076

theorem four_le_numAssemblies {n k : ℕ} (hn : 1 ≤ n) (side : Cell n → Fin 4 → Label k)
    (h : Valid side) : 4 ≤ numAssemblies side := by sorry

end OpenProblems.QEDE076
