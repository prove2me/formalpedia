-- Prove2me | Theorems.hex_a3.hex_7d.Thm_SmithLCM_det_lcmMat
-- name    : SmithLCM.det_lcmMat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:04:17.627673+00:00
-- url     : https://prove2.me/theorems/a37dfc5e-2529-5601-a6fc-d8e014c0d1cf
-- title:
--   Smith LCM: det lcm Mat
-- statement:
--   **El determinante del lcm, reducido a Smith.**
--       Dada `g` con `1/m = Σ_{d|m} g(d)` (premisa abierta, ver la cabecera):
--
--           det(lcm(i,j))_{i,j=1}^N = (Π k)² · Π_k g(k).
--
--       Con `g(n) = (1/n)·Π_{p|n}(1-p)` el lado derecho es `N! · Π_k Π_{p|k}(1-p)`,
--       verificado exactamente hasta N=12 en `verifica_lcm_det.py`.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithLCM.lean#L203-L211
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithLCM.lean#L203-L211

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic
import Definitions.hex_a5.hex_f7.Def_SmithLCM
set_option autoImplicit true
open Matrix
open SmithLCM
variable {R : Type*} [CommRing R]

theorem SmithLCM.det_lcmMat (N : ℕ) (g : ℕ → ℚ)
    (hyp : ∀ m, 1 ≤ m → (1 : ℚ) / m = ∑ d ∈ Nat.divisors m, g d) :
    (lcmMat N).det
      = (∏ i : Fin N, (((i : ℕ) + 1 : ℕ) : ℚ))
        * (∏ i : Fin N, (((i : ℕ) + 1 : ℕ) : ℚ))
        * ∏ i : Fin N, g ((i : ℕ) + 1) := by sorry
