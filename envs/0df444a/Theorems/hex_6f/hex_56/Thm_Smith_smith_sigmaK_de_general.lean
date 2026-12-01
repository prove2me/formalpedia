-- Prove2me | Theorems.hex_6f.hex_56.Thm_Smith_smith_sigmaK_de_general
-- name    : Smith.smith_sigmaK_de_general
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:08:15.945916+00:00
-- url     : https://prove2.me/theorems/6f56e35b-f1ce-505c-91cf-0908478f2469
-- title:
--   Smith: smith sigma K de general
-- statement:
--   La familia COMPLETA, para todo k: det(σ_k(gcd(i,j)))_{i,j=1}^N = (N!)^k.
--       k=1 recupera smith_sigma_de_general (con la σ de Mathlib en vez de la
--       suma escrita a mano). Verificado en Python (Fraction exacto) para
--       k=0,1,2,3, N=1..6 antes de formalizar.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithDeterminant.lean#L285-L296
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithDeterminant.lean#L285-L296

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Definitions.hex_e6.hex_5b.Def_SmithDeterminant
set_option autoImplicit true
open Matrix Redheffer
open Smith

theorem Smith.smith_sigmaK_de_general (N k : ℕ) :
    (smithF N (fun n => (ArithmeticFunction.sigma k n : ℤ))).det
      = (∏ i : Fin N, ((i : ℕ) + 1 : ℤ)) ^ k := by sorry
