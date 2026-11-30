-- Prove2me | Theorems.hex_bd.hex_84.Thm_RMT_matrixSmallestSingularValue_nonneg
-- name    : RMT.matrixSmallestSingularValue_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:53:21.612101+00:00
-- url     : https://prove2.me/theorems/bd8495c9-8357-51a8-891c-2d2f90b558b5
-- title:
--   RMT: matrix Smallest Singular Value nonneg
-- statement:
--   The RMT construction uses the matrix Smallest Singular Value nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L86-L88
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L86-L88

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]

theorem RMT.matrixSmallestSingularValue_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matrixSmallestSingularValue A := by sorry
