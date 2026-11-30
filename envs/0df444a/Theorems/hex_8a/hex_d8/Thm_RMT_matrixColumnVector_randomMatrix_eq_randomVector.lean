-- Prove2me | Theorems.hex_8a.hex_d8.Thm_RMT_matrixColumnVector_randomMatrix_eq_randomVector
-- name    : RMT.matrixColumnVector_randomMatrix_eq_randomVector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:30:24.005143+00:00
-- url     : https://prove2.me/theorems/8ad805ac-eff7-557d-8b94-1d72b6a19365
-- title:
--   RMT: matrix Column Vector random Matrix eq random Vector
-- statement:
--   The RMT construction uses the matrix Column Vector random Matrix eq random Vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L442-L446
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L442-L446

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

theorem RMT.matrixColumnVector_randomMatrix_eq_randomVector {m n : ℕ}
    (A : Fin m → Fin n → Ω → ℝ) (ω : Ω) (j : Fin n) :
    matrixColumnVector (randomMatrix A ω) j =
      HansonWright.randomVector (fun i => A i j) ω := by sorry
