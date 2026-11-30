-- Prove2me | Theorems.hex_69.hex_2e.Thm_BN_laplacianCoeff_correction_offDiag
-- name    : BN.laplacianCoeff_correction_offDiag
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:48:45.768438+00:00
-- url     : https://prove2.me/theorems/692e176e-5f54-54c3-b8cd-13faad8ba221
-- title:
--   BN: laplacian Coeff correction off Diag
-- statement:
--   The BN construction uses the laplacian Coeff correction off Diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L91-L109
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L91-L109

import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Lattice
import Definitions.hex_32.hex_95.Def_BN_M_Basic
set_option autoImplicit true
open BN
open Matrix Finset
open scoped Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
noncomputable section

theorem BN.laplacianCoeff_correction_offDiag (X : Matrix n n ℝ) {i j : n} (hij : i ≠ j) :
    ∑ p, ∑ q, laplacianCoeff X p q * vecMulVec (e p - e q) (e p - e q) i j =
      - laplacianCoeff X i j - laplacianCoeff X j i := by sorry
