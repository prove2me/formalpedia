-- Prove2me | Theorems.hex_71.hex_c2.Thm_BN_schurComplementEntry_submatrix
-- name    : BN.schurComplementEntry_submatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:03:52.083321+00:00
-- url     : https://prove2.me/theorems/71c27905-ade9-5b93-8ff9-9c5deb3c5601
-- title:
--   BN: schur Complement Entry submatrix
-- statement:
--   The BN construction uses the schur Complement Entry submatrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1423-L1432
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1423-L1432

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix

set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset

theorem BN.schurComplementEntry_submatrix {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix ι ι ℝ) (f : n → ι) (e : Fin r → n) (a b : n) :
    schurComplementEntry (A.submatrix f f) e a b =
      schurComplementEntry A (f ∘ e) (f a) (f b) := by sorry
