-- Prove2me | Theorems.hex_50.hex_23.Thm_Smith_smith_tau_de_general
-- name    : Smith.smith_tau_de_general
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:08:13.54116+00:00
-- url     : https://prove2.me/theorems/5023fe79-b746-5cfe-9657-6e02c6582944
-- title:
--   Smith: smith tau de general
-- statement:
--   Corolario, instancia NUEVA: f = τ (número de divisores), g = 1 (constante)
--       ⟹ det(τ(gcd(i,j)))_{i,j=1}^N = 1, para TODO N. g=1 es el caso más simple
--       posible de la hipótesis (τ(n) = Σ_{d∣n} 1 es la propia definición de τ vía
--       cardinalidad), y el producto ∏ g(i) = ∏ 1 = 1 no depende de N. Verificado
--       en Python (eliminación exacta con Fraction) antes de formalizar: N=1..9
--       dan todos 1.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithDeterminant.lean#L262-L266
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithDeterminant.lean#L262-L266

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Definitions.hex_e6.hex_5b.Def_SmithDeterminant
set_option autoImplicit true
open Matrix Redheffer
open Smith

theorem Smith.smith_tau_de_general (N : ℕ) :
    (smithF N (fun n => (n.divisors.card : ℤ))).det = 1 := by sorry
