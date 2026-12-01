-- Prove2me | Theorems.hex_6b.hex_bd.Thm_SmithLCM_det_lcm
-- name    : SmithLCM.det_lcm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:08:55.549154+00:00
-- url     : https://prove2.me/theorems/6bbd3290-6d0d-5f6b-8ed3-987e15fea546
-- title:
--   Smith LCM: det lcm
-- statement:
--   **El determinante del mínimo común múltiplo, incondicional.**
--
--           det(lcm(i,j))_{i,j=1}^N = (Π_{k≤N} k)² · Π_{k≤N} gLcm(k).
--
--       Sin premisas: la única que había la descarga `gLcm_spec`.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithLCM.lean#L239-L244
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithLCM.lean#L239-L244

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic
import Definitions.hex_a5.hex_f7.Def_SmithLCM
set_option autoImplicit true
open Matrix
open SmithLCM
variable {R : Type*} [CommRing R]

theorem SmithLCM.det_lcm (N : ℕ) :
    (lcmMat N).det
      = (∏ i : Fin N, (((i : ℕ) + 1 : ℕ) : ℚ))
        * (∏ i : Fin N, (((i : ℕ) + 1 : ℕ) : ℚ))
        * ∏ i : Fin N, gLcm ((i : ℕ) + 1) := by sorry
