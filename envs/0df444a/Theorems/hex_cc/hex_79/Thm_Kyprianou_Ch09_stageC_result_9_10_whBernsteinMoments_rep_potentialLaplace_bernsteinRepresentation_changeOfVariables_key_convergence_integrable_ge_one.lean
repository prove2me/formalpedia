-- Prove2me | Theorems.hex_cc.hex_79.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_integrable_ge_one
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_integrable_ge_one
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T22:18:40.458687+00:00
-- url     : https://prove2.me/theorems/cc792d0e-4998-56e2-9e54-ba2353183d2b
-- title:
--   KEY-CONV sub-leaf CONV-INT1: integrability of u^(x-1) on (0,1] for x >= 1 w.r.t. any finite measure
-- statement:
--   KEY-CONV sub-leaf CONV-INT1: the x ≥ 1 half of the integrability clause of KEY-CONV (Post–Widder convergence leaf of the Bernstein extension build, corrected form R1). For any finite measure γ on the real line and any real x ≥ 1, the function u ↦ u^(x−1) (real power) is integrable on the half-open interval (0, 1] with respect to γ: on (0, 1] the integrand is bounded in absolute value by 1 (since x − 1 ≥ 0) and continuous, and the restricted measure is finite. No moment or complete-monotonicity hypothesis is needed. This closes clause (1) of KEY-CONV for all x ≥ 1; the range 0 < x < 1, where u^(x−1) is unbounded near 0 and integrability must be extracted from the completely monotone moment data, is the separate sub-leaf CONV-SMALLX.
--
--   Formalization Note: the statement quantifies over an arbitrary measure γ with an IsFiniteMeasure hypothesis (the finiteness that repair R1 added to KEY-CONV), the interval is Set.Ioc 0 1, and the power is the real power (Real.rpow).
-- source:
--   Kyprianou (2006), Chapters 7 and 9 (Theorem 9.10 context); Track A Bernstein extension build (B2 + B3') for N2''' (bernsteinRepresentation), KEY-CONV sub-leaf CONV-INT1, 2026-12-06.

import Mathlib
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_integrable_ge_one :
  ∀ (γ : Measure ℝ), IsFiniteMeasure γ →
    ∀ x : ℝ, 1 ≤ x → IntegrableOn (fun u : ℝ => u ^ (x - 1)) (Set.Ioc 0 1) γ := by
  sorry

end Kyprianou.Ch09
