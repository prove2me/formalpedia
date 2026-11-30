-- Prove2me | Theorems.hex_bc.hex_e2.Thm_RMT_matrix_toEuclideanLin_isSymmetric_of_isSymm
-- name    : RMT.matrix_toEuclideanLin_isSymmetric_of_isSymm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:30:40.246178+00:00
-- url     : https://prove2.me/theorems/bce2e6df-db80-56ef-87f9-e7f221a3d862
-- title:
--   RMT: matrix to Euclidean Lin is Symmetric of is Symm
-- statement:
--   The RMT construction uses the matrix to Euclidean Lin is Symmetric of is Symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L794-L802
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L794-L802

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

theorem RMT.matrix_toEuclideanLin_isSymmetric_of_isSymm {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    A.toEuclideanLin.IsSymmetric := by sorry
