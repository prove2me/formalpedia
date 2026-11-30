-- Prove2me | Theorems.hex_bc.hex_a0.Thm_RMT_matrixBernstein_quadratic_envelope_ae_of_spectral_envelope
-- name    : RMT.matrixBernstein_quadratic_envelope_ae_of_spectral_envelope
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:39:37.28214+00:00
-- url     : https://prove2.me/theorems/bca0346f-6cf1-5782-8c27-c670808a14a8
-- title:
--   RMT: matrix Bernstein quadratic envelope ae of spectral envelope
-- statement:
--   A.e. pointwise quadratic envelope for one matrix Bernstein summand.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1212-L1222
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1212-L1222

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

theorem RMT.matrixBernstein_quadratic_envelope_ae_of_spectral_envelope {n N : ℕ}
    {μ : Measure Ω} {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (i : Fin N) {K l g : ℝ} (hK : 0 ≤ K)
    (hX_symmetric : ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K)
    (hscalar : ∀ x : ℝ, |x| ≤ K → Real.exp (l * x) ≤ 1 + l * x + g * x ^ 2) :
    ∀ᵐ ω ∂μ,
      NormedSpace.exp (l • X i ω) ≤
        1 + l • X i ω + g • (X i ω) ^ 2 := by sorry
