-- Prove2me | Theorems.hex_ae.hex_1c.Thm_BN_unrestrictedSquare_submatrix_eq_mul
-- name    : BN.unrestrictedSquare_submatrix_eq_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:21.888129+00:00
-- url     : https://prove2.me/theorems/ae1cf084-52f3-5cf7-91f1-cbba09a7a583
-- title:
--   BN: unrestricted Square submatrix eq mul
-- statement:
--   The BN construction uses the unrestricted Square submatrix eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L95-L101
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L95-L101

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}

theorem BN.unrestrictedSquare_submatrix_eq_mul (a : ι → ℝ) (t : κ → ℝ)
    {r c : Type*} (I : r → ι) (J : c → κ) :
    (unrestrictedSquare a t).submatrix I J =
      (unrestrictedSquareLeft a).submatrix I id *
        (unrestrictedSquareRight t).submatrix id J := by sorry
