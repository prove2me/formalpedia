-- Prove2me | Theorems.hex_58.hex_a5.Thm_Complex_sum_re_pos_of_mem_mvBetaConvergent
-- name    : Complex.sum_re_pos_of_mem_mvBetaConvergent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:23.646901+00:00
-- url     : https://prove2.me/theorems/58a5036b-ea9a-57ba-a5a0-e61a3c60fdfb
-- title:
--   Complex: sum re pos of mem mv Beta Convergent
-- statement:
--   The sum of parameters in `mvBetaConvergent` has positive real part.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Beta/Complex/Basic.lean#L45-L47
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Beta/Complex/Basic.lean#L45-L47

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_46.hex_29.Def_Dirichlet_Beta_Complex_Basic
set_option autoImplicit true
@[expose] public section
open Fintype
public section
noncomputable section
open Complex
variable {ι : Type*} [Fintype ι]

theorem Complex.sum_re_pos_of_mem_mvBetaConvergent [Nonempty ι] {b : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) : 0 < (∑ i, b i).re := by sorry
