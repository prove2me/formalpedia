-- Prove2me | Theorems.hex_cf.hex_91.Thm_FourierJacobi_Valuations_actual_minor_minimum
-- name    : FourierJacobi.Valuations.actual_minor_minimum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T13:27:57.113876+00:00
-- url     : https://prove2.me/theorems/cf91713b-e17a-4c8d-bb90-682bbd5ccbf2
-- title:
--   Valuations: actual minor minimum
-- statement:
--   The Valuations construction uses the actual minor minimum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Valuations/MatrixBridge.lean#L68-L88
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Valuations/MatrixBridge.lean#L68-L88

import Definitions.hex_79.hex_49.Def_FourierJacobi_Algebra_Matrices
import Definitions.hex_02.hex_be.Def_FourierJacobi_Valuations_Cartan
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.AddGroupWithTop
import Mathlib.Tactic.LinearCombination
import Definitions.hex_db.hex_ff.Def_FourierJacobi_Valuations_MatrixBridge
set_option autoImplicit false
open FourierJacobi
open FourierJacobi.Valuations
open LocalMatrix
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

theorem FourierJacobi.Valuations.actual_minor_minimum (v : AddValuation K (WithTop ℤ))
    (a x y z : K) (ha : a ≠ 0) :
    matrixMinimum v (secondCompound (g a x y z)) = minorListMinimum v a x y z := by sorry
