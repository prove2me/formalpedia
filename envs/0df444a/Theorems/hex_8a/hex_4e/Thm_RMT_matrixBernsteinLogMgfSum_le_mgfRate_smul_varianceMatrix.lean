-- Prove2me | Theorems.hex_8a.hex_4e.Thm_RMT_matrixBernsteinLogMgfSum_le_mgfRate_smul_varianceMatrix
-- name    : RMT.matrixBernsteinLogMgfSum_le_mgfRate_smul_varianceMatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:39:58.978261+00:00
-- url     : https://prove2.me/theorems/8a4e27bd-e913-5af0-a6e3-fd150781f193
-- title:
--   RMT: matrix Bernstein Log Mgf Sum le mgf Rate smul variance Matrix
-- statement:
--   HDP Step 3, deterministic log-sum form.
--
--   If every individual matrix MGF satisfies
--   `E exp(λXᵢ) ⪯ exp(g(λ) E Xᵢ²)`, then the logarithmic sum appearing after the Lieb recursion is
--   bounded by `g(λ) ∑ᵢ E Xᵢ²`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1607-L1662
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1607-L1662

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

theorem RMT.matrixBernsteinLogMgfSum_le_mgfRate_smul_varianceMatrix {n N : ℕ}
    (μ : Measure Ω) (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) {K l : ℝ}
    (hindividual_pos : ∀ i, (matrixBernsteinIndividualMgf μ X l i).PosDef)
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (hindividual_mgf_bound :
      ∀ i,
        matrixBernsteinIndividualMgf μ X l i ≤
          NormedSpace.exp
            (matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ)) :
    matrixBernsteinLogMgfSum μ X l ≤
      matrixBernsteinMgfRate K l • matrixBernsteinVarianceMatrix μ X := by sorry
