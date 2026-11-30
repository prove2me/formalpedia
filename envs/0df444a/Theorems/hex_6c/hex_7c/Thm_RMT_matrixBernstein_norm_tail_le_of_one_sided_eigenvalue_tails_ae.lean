-- Prove2me | Theorems.hex_6c.hex_7c.Thm_RMT_matrixBernstein_norm_tail_le_of_one_sided_eigenvalue_tails_ae
-- name    : RMT.matrixBernstein_norm_tail_le_of_one_sided_eigenvalue_tails_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:37:37.918285+00:00
-- url     : https://prove2.me/theorems/6c7cd677-3de7-551b-a2b4-49fe0e8aadfe
-- title:
--   RMT: matrix Bernstein norm tail le of one sided eigenvalue tails ae
-- statement:
--   The final two-sided union-bound step in HDP Theorem 5.4.1, with the event inclusion required only
--   almost surely.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1450-L1476
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1450-L1476

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72

theorem RMT.matrixBernstein_norm_tail_le_of_one_sided_eigenvalue_tails_ae {n N : ℕ}
    (hn : 0 < n) (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {σ_sq K t : ℝ} (ht : 0 ≤ t)
    (hsubset : matrixBernsteinNormEventAESubsetUpperLower μ hn X)
    (hupper :
      (μ (matrixBernsteinUpperTailEvent hn X t)).toReal ≤
        matrixBernsteinOneSidedTailBound n σ_sq K t)
    (hlower :
      (μ (matrixBernsteinLowerTailEvent hn X t)).toReal ≤
        matrixBernsteinOneSidedTailBound n σ_sq K t) :
    (μ {ω | ‖matrixBernsteinSum X ω‖ ≥ t}).toReal ≤
      matrixBernsteinTailBound n σ_sq K t := by sorry
