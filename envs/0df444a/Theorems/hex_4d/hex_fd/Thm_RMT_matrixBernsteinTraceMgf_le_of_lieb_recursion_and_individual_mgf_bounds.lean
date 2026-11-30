-- Prove2me | Theorems.hex_4d.hex_fd.Thm_RMT_matrixBernsteinTraceMgf_le_of_lieb_recursion_and_individual_mgf_bounds
-- name    : RMT.matrixBernsteinTraceMgf_le_of_lieb_recursion_and_individual_mgf_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:40:02.244363+00:00
-- url     : https://prove2.me/theorems/4dfd7637-dd1a-5c7a-a10f-5720afa0613e
-- title:
--   RMT: matrix Bernstein Trace Mgf le of lieb recursion and individual mgf bounds
-- statement:
--   Combines the Lieb-recursion trace bound (HDP (5.17)) with the individual matrix MGF Loewner
--   bounds (HDP Lemma 5.4.10) to obtain the variance-matrix trace bound.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1668-L1700
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1668-L1700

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

theorem RMT.matrixBernsteinTraceMgf_le_of_lieb_recursion_and_individual_mgf_bounds {n N : ℕ}
    (μ : Measure Ω) (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) {K l : ℝ}
    (hindividual_pos : ∀ i, (matrixBernsteinIndividualMgf μ X l i).PosDef)
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (hlieb_recursion :
      matrixBernsteinTraceMgf μ X l ≤
        Matrix.trace (NormedSpace.exp (matrixBernsteinLogMgfSum μ X l)))
    (hindividual_mgf_bound :
      ∀ i,
        matrixBernsteinIndividualMgf μ X l i ≤
          NormedSpace.exp
            (matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ)) :
    matrixBernsteinTraceMgf μ X l ≤
      Matrix.trace
        (NormedSpace.exp (matrixBernsteinMgfRate K l • matrixBernsteinVarianceMatrix μ X)) := by sorry
