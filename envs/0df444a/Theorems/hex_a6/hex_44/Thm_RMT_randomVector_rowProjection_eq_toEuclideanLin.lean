-- Prove2me | Theorems.hex_a6.hex_44.Thm_RMT_randomVector_rowProjection_eq_toEuclideanLin
-- name    : RMT.randomVector_rowProjection_eq_toEuclideanLin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:27:41.946786+00:00
-- url     : https://prove2.me/theorems/a644fc3c-f89a-57ca-82b0-2c93a4c3536c
-- title:
--   RMT: random Vector row Projection eq to Euclidean Lin
-- statement:
--   The RMT construction uses the random Vector row Projection eq to Euclidean Lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2501-L2513
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2501-L2513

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

theorem RMT.randomVector_rowProjection_eq_toEuclideanLin {m n : ℕ}
    (A : Fin m → Fin n → Ω → ℝ) (ω : Ω) (x : EuclideanSpace ℝ (Fin n)) :
    HansonWright.randomVector
        (fun i : Fin m => fun ω => inner ℝ (randomMatrixRowVector A i ω) x) ω =
      (randomMatrix A ω).toEuclideanLin x := by sorry
