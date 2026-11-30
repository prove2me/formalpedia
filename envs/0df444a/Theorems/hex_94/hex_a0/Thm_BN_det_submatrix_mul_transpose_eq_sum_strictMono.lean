-- Prove2me | Theorems.hex_94.hex_a0.Thm_BN_det_submatrix_mul_transpose_eq_sum_strictMono
-- name    : BN.det_submatrix_mul_transpose_eq_sum_strictMono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:01:42.381935+00:00
-- url     : https://prove2.me/theorems/94a0141e-7c22-4029-bc03-3f9d3c7cbc53
-- title:
--   BN: det submatrix mul transpose eq sum strict Mono
-- statement:
--   Cauchy–Binet for a product of two three-column real matrices. The sum
--   runs over the strictly increasing maps `Fin r → Fin 3` (equivalently, the
--   `C(3, r)` increasing embeddings, enumerated as the unique empty map, the
--   three constants, `Fin.succAbove`, and `id`). For `r > 3` both sides are
--   zero.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L248-L257
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L248-L257

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
set_option autoImplicit true
open Function Matrix
open BN
variable {m n : Type*} [LinearOrder m] [LinearOrder n]
variable {ι κ : Type*}

theorem BN.det_submatrix_mul_transpose_eq_sum_strictMono {r : ℕ}
    (X : Matrix ι (Fin 3) ℝ) (Y : Matrix κ (Fin 3) ℝ)
    (I : Fin r → ι) (J : Fin r → κ) :
    ((X * Yᵀ).submatrix I J).det =
      ∑ S : StrictMonoFin3 r,
        (X.submatrix I S.1).det * (Y.submatrix J S.1).det := by sorry
