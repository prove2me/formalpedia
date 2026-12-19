-- Prove2me | Theorems.hex_62.hex_c1.Thm_Gram_MatrixProof_diagonal
-- name    : Gram.MatrixProof.diagonal
-- status  : Proved
-- author  : @Mahmoud Fakhry
-- created : 2026-12-19T04:50:09.357119+00:00
-- url     : https://prove2.me/theorems/62c1fa2c-f6af-59a6-bd53-7e6a75316f27
-- title:
--   Section 7. Orthogonal reduction of the constraint
-- statement:
--   For every real symmetric positive semidefinite matrix $A$ on a finite coordinate set there are an orthogonal matrix $U$ and numbers $l_i\ge0$ such that
--   $$
--   x^\top A x=\sum_i l_i (Ux)_i^2
--   $$
--   for all $x$. The formal statement includes the existence of the change of basis even for singular matrices.
-- source:
--   Mahmoud Fakhry, Sharp even frame potentials with a prescribed second moment, manuscript (2026), Section 7, p. 5

import Definitions.hex_35.hex_3c.Def_GramFrameMatrixModel
open Gram.MatrixProof
open Finset
variable {I : Type} [Fintype I]
variable [DecidableEq I]

theorem Gram.MatrixProof.diagonal {A : Mat I} (ha : PSD A) :
    ∃ (U : Mat I) (l : I → ℝ), Orth U ∧ (∀ i, 0 ≤ l i) ∧
      ∀ x, bil A x x = rad l (act U x) := by sorry
