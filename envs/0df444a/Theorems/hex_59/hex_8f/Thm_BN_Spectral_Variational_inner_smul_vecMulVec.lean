-- Prove2me | Theorems.hex_59.hex_8f.Thm_BN_Spectral_Variational_inner_smul_vecMulVec
-- name    : BN.Spectral.Variational.inner_smul_vecMulVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:25:22.344214+00:00
-- url     : https://prove2.me/theorems/598ffa5e-35ed-4f91-b667-3b7dceac1e6d
-- title:
--   Variational: inner smul vec Mul Vec
-- statement:
--   The Variational construction uses the inner smul vec Mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Variational.lean#L348-L350
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Variational.lean#L348-L350

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_d0.hex_b3.Def_BN_Spectral_Variational
set_option autoImplicit true
open BN
open Matrix Finset
open scoped InnerProductSpace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
set_option linter.unusedSectionVars false
noncomputable section

theorem BN.Spectral.Variational.inner_smul_vecMulVec (r : ℝ) (C : Matrix n n ℝ) (u : n → ℝ) :
    inner C (r • vecMulVec u u) = r * (u ⬝ᵥ C *ᵥ u) := by sorry

alias «BN».«inner_smul_vecMulVec» := BN.Spectral.Variational.inner_smul_vecMulVec
