-- Prove2me | Theorems.hex_be.hex_a5.Thm_Kyprianou_Ch06_Bridges_admissibleSignedConeRootApproximationV2
-- name    : Kyprianou.Ch06.Bridges.admissibleSignedConeRootApproximationV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:19:19.075961+00:00
-- url     : https://prove2.me/theorems/bea5ee11-4a63-5cc3-9ad9-0bb8e7a46710
-- title:
--   Signed iid convolution roots with uniformly bounded coordinate Laplace deficits
-- statement:
--   Choose the (n+1)-fold roots of the admissible factor. The finite iid sum law and sign-support theorem transfer the sign to each root. Mixed exponential transforms have the exact convolution power identities. The positive marginal Laplace transforms and the logarithmic inequality bound both scaled deficits uniformly.
-- source:
--   Kyprianou (2006), Corollary 6.19

import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
import Mathlib
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.admissibleSignedConeRootApproximationV2 (positive : Bool) (mu : Measure (NNReal × Real))
    (h : IsAdmissibleWienerHopfFactor positive mu) :
    ∃ (nu : Nat → Measure (NNReal × Real)) (C : Real),
      0 ≤ C ∧ ∀ n : Nat,
      IsProbabilityMeasure (nu n) ∧
      (∀ᵐ z ∂nu n, if positive then 0 ≤ z.2 else z.2 ≤ 0) ∧
      (∀ a b : Complex,
        (∫ z, Complex.exp (a*(↑(z.1 : Real) : Complex)+b*(z.2 : Complex)) ∂mu) =
        (∫ z, Complex.exp (a*(↑(z.1 : Real) : Complex)+b*(z.2 : Complex)) ∂nu n)^(n+1)) ∧
      (↑(n+1) : Real) * (1 - ∫ z, Real.exp (-(z.1 : Real)) ∂nu n) ≤ C ∧
      (↑(n+1) : Real) * (1 - ∫ z, Real.exp (-|z.2|) ∂nu n) ≤ C := by
  sorry
