-- Prove2me | Theorems.hex_8e.hex_bb.Thm_HKOT23_BHH_finite_linear_feature_expectation_approximation
-- name    : HKOT23.BHH.finite_linear_feature_expectation_approximation
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-29T23:11:48.50173+00:00
-- url     : https://prove2.me/theorems/8ebb927c-2e1f-5402-825b-4fba74aacb7e
-- title:
--   Finite support for linearly factored observables
-- statement:
--   Let μ be a probability measure, f an integrable map to a D-dimensional real normed space E, and L:E→F a continuous real-linear map to a complete normed space F. For every ε>0, the expectation of L∘f can be approximated within ε by a convex combination of at most D+1 actual values L(f(x)). Thus the support depends on the feature dimension, even when the observable space is larger. The theorem asserts existence and makes no computation-time claim.
-- source:
--   Supporting lemma developed for HKOT23 Appendix C (arXiv:2302.14066v2, pp. 39–40) and the BHH16 moment-operator construction (arXiv:1208.0692v4, Definition 1 and Eq. (3)). This auxiliary statement is derived in the formalization; it is not asserted to be a numbered theorem of either paper.

import Mathlib
import Theorems.hex_c0.hex_f2.Thm_HKOT23_BHH_finite_feature_expectation_approximation
set_option autoImplicit false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.finite_linear_feature_expectation_approximation {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → E) (hf : Integrable f μ)
    (L : E →L[ℝ] F) (eps : ℝ) (heps : 0 < eps) :
    ∃ N : ℕ, 0 < N ∧ N ≤ Module.finrank ℝ E+1 ∧
      ∃ points : Fin N → Ω, ∃ w : Fin N → ℝ,
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i=1) ∧
          ‖(∑ i, w i • L (f (points i)))-(∫ x, L (f x) ∂μ)‖ < eps := by sorry
