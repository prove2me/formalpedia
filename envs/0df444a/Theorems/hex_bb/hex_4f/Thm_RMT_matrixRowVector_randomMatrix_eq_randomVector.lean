-- Prove2me | Theorems.hex_bb.hex_4f.Thm_RMT_matrixRowVector_randomMatrix_eq_randomVector
-- name    : RMT.matrixRowVector_randomMatrix_eq_randomVector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:30:24.684341+00:00
-- url     : https://prove2.me/theorems/bb4f1a0f-6a6e-5796-99f2-66273225394e
-- title:
--   RMT: matrix Row Vector random Matrix eq random Vector
-- statement:
--   The RMT construction uses the matrix Row Vector random Matrix eq random Vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L449-L453
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L449-L453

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

theorem RMT.matrixRowVector_randomMatrix_eq_randomVector {m n : ℕ}
    (A : Fin m → Fin n → Ω → ℝ) (ω : Ω) (i : Fin m) :
    matrixRowVector (randomMatrix A ω) i =
      HansonWright.randomVector (fun j => A i j) ω := by sorry
