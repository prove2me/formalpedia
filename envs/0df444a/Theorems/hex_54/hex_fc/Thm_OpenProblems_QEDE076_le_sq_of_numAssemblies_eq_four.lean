-- Prove2me | Theorems.hex_54.hex_fc.Thm_OpenProblems_QEDE076_le_sq_of_numAssemblies_eq_four
-- name    : OpenProblems.QEDE076.le_sq_of_numAssemblies_eq_four
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T18:34:14.602032+00:00
-- url     : https://prove2.me/theorems/54fcc0b0-6ff9-5ce5-b09b-aff6a33d14f5
-- title:
--   A uniquely assembling jigsaw needs n at most (2k+1)^2
-- statement:
--   Let `side` be an $n\times n$ jigsaw with $k$ edge types ($n \ge 1$) that has exactly four assemblies, i.e. exactly one assembly up to the four rotations of the whole square. Then $n \le (2k+1)^2$; equivalently $k \ge (\sqrt n - 1)/2$, so $k(n) = \Omega(\sqrt n)$.
--
--   Two pieces of such a jigsaw can never carry the same four labels. If pieces $p \ne q$ did, exchanging them without turning either would leave the labels shown on every cell of the grid exactly as they were, so it would be an assembly; it is none of the four rotations, because it turns no piece while fixing no piece's position, and that would be a fifth assembly.
--
--   So the map sending a piece to its quadruple of labels is injective. Each of the four sides carries one of $2k+1$ labels (flat, or one of $k$ types as a tab or as a blank), hence $n^2 \le (2k+1)^4$.
--
--   **Role.** This is the known half of QED-E076: the counting bound that forces $k(n) = \Omega(\sqrt n)$. The open half is whether $O(\sqrt n)$ types suffice.
-- source:
--   Derived statement, proved here: the counting lower bound k = Omega(sqrt n) of QED open problem QED-E076, https://floration.github.io/QED/#QED-E076, from the fact that a uniquely assembling jigsaw has all its pieces carrying different labels.

import Mathlib
import Definitions.hex_10.hex_f2.Def_QED_E076

namespace OpenProblems.QEDE076

theorem le_sq_of_numAssemblies_eq_four {n k : ℕ} (hn : 1 ≤ n) (side : Cell n → Fin 4 → Label k)
    (h : Valid side) (h4 : numAssemblies side = 4) : n ≤ (2 * k + 1) ^ 2 := by sorry

end OpenProblems.QEDE076
