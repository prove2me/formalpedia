-- Prove2me | Theorems.hex_71.hex_2c.Thm_RMT_matrixLargestSingularValue_nonneg
-- name    : RMT.matrixLargestSingularValue_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:53:21.332687+00:00
-- url     : https://prove2.me/theorems/712c913a-e9a9-5d69-966d-0499734c140b
-- title:
--   RMT: matrix Largest Singular Value nonneg
-- statement:
--   The RMT construction uses the matrix Largest Singular Value nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L81-L83
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L81-L83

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

theorem RMT.matrixLargestSingularValue_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matrixLargestSingularValue A := by sorry
