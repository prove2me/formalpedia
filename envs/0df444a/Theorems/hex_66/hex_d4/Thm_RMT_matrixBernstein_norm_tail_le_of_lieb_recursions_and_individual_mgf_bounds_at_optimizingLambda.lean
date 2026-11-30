-- Prove2me | Theorems.hex_66.hex_d4.Thm_RMT_matrixBernstein_norm_tail_le_of_lieb_recursions_and_individual_mgf_bounds_at_optimizingLambda
-- name    : RMT.matrixBernstein_norm_tail_le_of_lieb_recursions_and_individual_mgf_bounds_at_optimizingLambda
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:40:27.426006+00:00
-- url     : https://prove2.me/theorems/66d4c74f-18a7-5a93-b324-b01cfa55db62
-- title:
--   RMT: matrix Bernstein norm tail le of lieb recursions and individual mgf bounds at optimizing Lambda
-- statement:
--   The nondegenerate HDP norm-tail bound from the exact remaining Step 2 and Step 3 hypotheses:
--
--   * the Lieb-recursion trace bounds for `X` and `-X`, and
--   * the individual matrix MGF Loewner bounds of HDP Lemma 5.4.10 for `X` and `-X`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L2301-L2391
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L2301-L2391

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

theorem RMT.matrixBernstein_norm_tail_le_of_lieb_recursions_and_individual_mgf_bounds_at_optimizingLambda
    {n N : ℕ} (hn : 0 < n)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K t : ℝ}
    (hσ : 0 < matrixBernsteinVarianceProxy μ X) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (htrace_int : Integrable
      (fun ω =>
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
              matrixBernsteinSum X ω))) μ)
    (htrace_int_neg : Integrable
      (fun ω =>
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
              matrixBernsteinSum (fun i ω => -X i ω) ω))) μ)
    (hindividual_pos :
      ∀ i,
        (matrixBernsteinIndividualMgf μ X
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) i).PosDef)
    (hindividual_pos_neg :
      ∀ i,
        (matrixBernsteinIndividualMgf μ (fun i ω => -X i ω)
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) i).PosDef)
    (hlieb_recursion :
      matrixBernsteinTraceMgf μ X
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) ≤
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinLogMgfSum μ X
              (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t))))
    (hlieb_recursion_neg :
      matrixBernsteinTraceMgf μ (fun i ω => -X i ω)
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) ≤
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinLogMgfSum μ (fun i ω => -X i ω)
              (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t))))
    (hindividual_mgf_bound :
      ∀ i,
        matrixBernsteinIndividualMgf μ X
            (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) i ≤
          NormedSpace.exp
            (matrixBernsteinMgfRate K
                (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) •
              ∫ ω, (X i ω) ^ 2 ∂μ))
    (hindividual_mgf_bound_neg :
      ∀ i,
        matrixBernsteinIndividualMgf μ (fun i ω => -X i ω)
            (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) i ≤
          NormedSpace.exp
            (matrixBernsteinMgfRate K
                (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) •
              ∫ ω, ((-X i ω) ^ 2) ∂μ)) :
    (μ {ω | ‖matrixBernsteinSum X ω‖ ≥ t}).toReal ≤
      matrixBernsteinTailBound n (matrixBernsteinVarianceProxy μ X) K t := by sorry
