-- Prove2me | Theorems.hex_ba.hex_cd.Thm_Complex_mvBeta_ne_zero
-- name    : Complex.mvBeta_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:09:58.656504+00:00
-- url     : https://prove2.me/theorems/bacd8e22-0ffc-5e69-ba81-7c29165f61df
-- title:
--   Complex: mv Beta ne zero
-- statement:
--   The multivariate Beta function does not vanish on its convergence domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Beta/Complex/Basic.lean#L50-L54
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Beta/Complex/Basic.lean#L50-L54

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

theorem Complex.mvBeta_ne_zero [Nonempty ι] {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) :
    mvBeta b ≠ 0 := by sorry
