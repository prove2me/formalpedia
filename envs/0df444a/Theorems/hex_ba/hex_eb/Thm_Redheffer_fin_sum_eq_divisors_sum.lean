-- Prove2me | Theorems.hex_ba.hex_eb.Thm_Redheffer_fin_sum_eq_divisors_sum
-- name    : Redheffer.fin_sum_eq_divisors_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:03:39.547963+00:00
-- url     : https://prove2.me/theorems/baeb9cf7-b3e9-5a73-b5d4-4fee4a693375
-- title:
--   Redheffer: fin sum eq divisors sum
-- statement:
--   Puente Fin N ↔ Nat.divisors: la suma con indicador de divisibilidad sobre
--       Fin N (con los divisores POSIBLES 1..N) coincide con la suma real sobre
--       los divisores de m, cuando m ≤ N (así ningún divisor se escapa del rango).
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L150-L182
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L150-L182

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
set_option autoImplicit true
open Matrix
open scoped ArithmeticFunction.Moebius
open Redheffer

theorem Redheffer.fin_sum_eq_divisors_sum (N : ℕ) (m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (∑ x : Fin N, if (x : ℕ) + 1 ∣ m then (μ ((x : ℕ) + 1) : ℤ) else 0)
      = ∑ d ∈ Nat.divisors m, (μ d : ℤ) := by sorry
