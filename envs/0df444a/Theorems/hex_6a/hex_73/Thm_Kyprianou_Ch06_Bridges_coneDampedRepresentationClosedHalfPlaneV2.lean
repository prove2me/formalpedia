-- Prove2me | Theorems.hex_6a.hex_73.Thm_Kyprianou_Ch06_Bridges_coneDampedRepresentationClosedHalfPlaneV2
-- name    : Kyprianou.Ch06.Bridges.coneDampedRepresentationClosedHalfPlaneV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:40:49.946991+00:00
-- url     : https://prove2.me/theorems/6a73bbd0-29a0-415b-b3a4-776a1e1209db
-- title:
--   Extend the signed cone representation to the closed right half-planes
-- statement:
--   The complex exponential kernel is dominated by a constant times the truncated first moment uniformly as positive real parts approach zero. Dominated convergence extends the identity and proves kernel integrability at the boundary. Nonpositive real jump exponents imply the marginal Laplace bounds.
-- source:
--   Kyprianou (2006), Corollary 6.19

import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.coneDampedRepresentationClosedHalfPlaneV2 (mu J : Measure (NNReal × Real)) [IsProbabilityMeasure mu]
    (d b : Real) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (hi : Integrable (fun z => min 1 ((z.1 : Real)+|z.2|)) J)
    (hrep : ∀ (a c : Complex), 0 < a.re → 0 < c.re →
      (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex)) ∂mu) =
        Complex.exp (-a*(d : Complex)-c*(b : Complex) +
          ∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex))-1 ∂J)) :
    (∀ a c : Complex, 0 ≤ a.re → 0 ≤ c.re →
      Integrable (fun z => Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex))-1) J ∧
      (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex)) ∂mu) =
        Complex.exp (-a*(d : Complex)-c*(b : Complex) +
          ∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex))-1 ∂J)) ∧
    (∀ s : Real, 0 ≤ s →
      (∫ z, Real.exp (-s*(z.1 : Real)) ∂mu) ≤ Real.exp (-s*d)) ∧
    (∀ s : Real, 0 ≤ s →
      (∫ z, Real.exp (-s*|z.2|) ∂mu) ≤ Real.exp (-s*b)) := by
  sorry
