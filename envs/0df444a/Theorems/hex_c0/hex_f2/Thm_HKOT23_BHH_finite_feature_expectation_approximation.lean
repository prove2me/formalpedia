-- Prove2me | Theorems.hex_c0.hex_f2.Thm_HKOT23_BHH_finite_feature_expectation_approximation
-- name    : HKOT23.BHH.finite_feature_expectation_approximation
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-29T23:09:39.086516+00:00
-- url     : https://prove2.me/theorems/c0f25f74-8321-5720-a888-caf96c07135b
-- title:
--   Finite support for approximate feature expectations
-- statement:
--   Let μ be a probability measure on a measurable space Ω, and let f:Ω→E be integrable, where E is a finite-dimensional real normed vector space of dimension D. For every ε>0 there are N actual points of Ω and nonnegative weights w summing to one, with 1≤N≤D+1, such that the weighted feature average differs from ∫f dμ in norm by less than ε. The support bound is independent of ε. This is a Caratheodory approximation of an expectation, not an efficient algorithm for finding the points or weights.
-- source:
--   Supporting lemma developed for HKOT23 Appendix C (arXiv:2302.14066v2, pp. 39–40) and the BHH16 moment-operator construction (arXiv:1208.0692v4, Definition 1 and Eq. (3)). This auxiliary statement is derived in the formalization; it is not asserted to be a numbered theorem of either paper.

import Mathlib
set_option autoImplicit false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.finite_feature_expectation_approximation {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → E) (hf : Integrable f μ)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ N : ℕ, 0 < N ∧ N ≤ Module.finrank ℝ E+1 ∧
      ∃ points : Fin N → Ω, ∃ w : Fin N → ℝ,
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i=1) ∧
          ‖(∑ i, w i • f (points i))-(∫ x, f x ∂μ)‖ < eps := by sorry
