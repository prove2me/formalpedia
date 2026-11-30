-- Prove2me | Theorems.hex_73.hex_f2.Thm_RMT_matrixBernstein_norm_tail_le_of_lieb_recursions_and_mgfRate_scalar_envelope_at_optimizingLambda
-- name    : RMT.matrixBernstein_norm_tail_le_of_lieb_recursions_and_mgfRate_scalar_envelope_at_optimizingLambda
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:40:28.302665+00:00
-- url     : https://prove2.me/theorems/73f2560d-941c-592b-a31f-e8e8cba56cc8
-- title:
--   RMT: matrix Bernstein norm tail le of lieb recursions and mgf Rate scalar envelope at optimizing Lambda
-- statement:
--   The nondegenerate HDP norm-tail bound after the Lieb recursion and the scalar Bernstein envelope.
--
--   This discharges the individual matrix-MGF hypotheses in
--   `matrixBernstein_norm_tail_le_of_lieb_recursions_and_individual_mgf_bounds_at_optimizingLambda`
--   using the functional-calculus reduction for HDP Lemma 5.4.10. The only remaining Step 3 input is
--   the scalar inequality
--   `exp(λx) ≤ 1 + λx + g(λ)x²` on `[-K, K]`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L2402-L2521
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L2402-L2521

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

theorem RMT.matrixBernstein_norm_tail_le_of_lieb_recursions_and_mgfRate_scalar_envelope_at_optimizingLambda
    {n N : ℕ} (hn : 0 < n)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K t : ℝ}
    (hσ : 0 < matrixBernsteinVarianceProxy μ X) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (h_integrable : ∀ i, Integrable (X i) μ)
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (h_mean_zero : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K)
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
    (h_exp_int :
      ∀ i,
        Integrable
          (fun ω =>
            NormedSpace.exp
              (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
                X i ω)) μ)
    (h_exp_int_neg :
      ∀ i,
        Integrable
          (fun ω =>
            NormedSpace.exp
              (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
                (-X i ω))) μ)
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
    (hscalar :
      ∀ x : ℝ, |x| ≤ K →
        Real.exp (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t * x) ≤
          1 +
            matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t * x +
              matrixBernsteinMgfRate K
                (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) *
                x ^ 2) :
    (μ {ω | ‖matrixBernsteinSum X ω‖ ≥ t}).toReal ≤
      matrixBernsteinTailBound n (matrixBernsteinVarianceProxy μ X) K t := by sorry
