-- Prove2me | Theorems.hex_8a.hex_7e.Thm_P2M_BN_GramAux_inner_smul_vecMulVec__d40d28823395
-- name    : P2M_BN_GramAux_inner_smul_vecMulVec__d40d28823395
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:37:44.744815+00:00
-- url     : https://prove2.me/theorems/8a7efe89-4b27-5e2f-b6a0-67521051abbc
-- title:
--   P2 M BN Gram Aux inner smul vec Mul Vec  d40d28823395: P2 M BN Gram Aux inner smul vec Mul Vec  d40d28823395
-- statement:
--   The P2 M BN Gram Aux inner smul vec Mul Vec  d40d28823395 construction uses the P2 M BN Gram Aux inner smul vec Mul Vec  d40d28823395 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Gram.lean#L363-L365
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Gram.lean#L363-L365

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c5.hex_f8.Def_BN_Spectral_Weighted
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_cf.hex_1e.Def_BN_Spectral_Gram
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
open BN.GramAux
open Finset
open scoped InnerProductSpace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
set_option linter.unusedSectionVars false
noncomputable section

theorem P2M_BN_GramAux_inner_smul_vecMulVec__d40d28823395 (r : ℝ) (C : Matrix n n ℝ) (u : n → ℝ) :
    inner C (r • vecMulVec u u) = r * (u ⬝ᵥ C *ᵥ u) := by sorry

alias «BN».«GramAux».«inner_smul_vecMulVec'» := P2M_BN_GramAux_inner_smul_vecMulVec__d40d28823395
