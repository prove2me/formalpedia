-- Prove2me | Theorems.hex_ae.hex_1f.Thm_BN_N_ge_one
-- name    : BN.N_ge_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:14.939648+00:00
-- url     : https://prove2.me/theorems/ae1f84e1-8330-4aea-8f30-bbf2111d4852
-- title:
--   BN: N ge one
-- statement:
--   The BN construction uses the N ge one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L447-L463
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L447-L463

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_0f.hex_c1.Def_BN_Kernel_N
set_option autoImplicit true
open BN
open Function Matrix Set
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)

theorem BN.N_ge_one (x : ℝ) (hq : ∀ i, 0 < q i) (hx : 0 ≤ x)
    (htmono : Monotone t) (htpos : ∀ i, 0 < t i) :
    1 ≤ N t q x := by sorry
