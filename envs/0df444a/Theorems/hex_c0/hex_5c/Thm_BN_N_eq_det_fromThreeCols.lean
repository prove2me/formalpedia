-- Prove2me | Theorems.hex_c0.hex_5c.Thm_BN_N_eq_det_fromThreeCols
-- name    : BN.N_eq_det_fromThreeCols
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:46.265684+00:00
-- url     : https://prove2.me/theorems/c05c8a58-812a-4e07-a3cc-802035e50cf4
-- title:
--   BN: N eq det from Three Cols
-- statement:
--   The BN construction uses the N eq det from Three Cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L122-L133
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L122-L133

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

theorem BN.N_eq_det_fromThreeCols (hq : ∀ i, 0 < q i) (x : ℝ) :
    N t q x =
      (fromThreeCols (𝒜 t q *ᵥ Pi.single 0 1) (𝒜 t q *ᵥ Pi.single 1 1)
        (bhat t q x)).det := by sorry
