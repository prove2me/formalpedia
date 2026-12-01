-- Prove2me | Theorems.hex_56.hex_94.Thm_Smith_smith_clasico_de_general
-- name    : Smith.smith_clasico_de_general
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:08:02.043085+00:00
-- url     : https://prove2.me/theorems/56944e38-0324-5ca3-991f-bb7a401c111f
-- title:
--   Smith: smith clasico de general
-- statement:
--   Corolario: Smith clásico, reobtenido del teorema general (no una prueba
--       aparte — es la instancia f=id, g=φ, vía la identidad de Gauss).
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithDeterminant.lean#L239-L243
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithDeterminant.lean#L239-L243

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Definitions.hex_e6.hex_5b.Def_SmithDeterminant
set_option autoImplicit true
open Matrix Redheffer
open Smith

theorem Smith.smith_clasico_de_general (N : ℕ) :
    (smithF N (fun n => (n : ℤ))).det = ∏ i : Fin N, (Nat.totient ((i : ℕ) + 1) : ℤ) := by sorry
