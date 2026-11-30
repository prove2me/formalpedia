-- Prove2me | Theorems.hex_c1.hex_97.Thm_Kyprianou_Ch06_Bridges_admissibleConeCompactLimitV2
-- name    : Kyprianou.Ch06.Bridges.admissibleConeCompactLimitV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:30:21.347925+00:00
-- url     : https://prove2.me/theorems/c1975d3f-89c5-41ee-ab5e-db5f96b28844
-- title:
--   Compact directional root limit for a signed admissible factor
-- statement:
--   Lift the weighted convolution roots to the compact cube of exponential coordinates and their deficit ratio. Uniform mass bounds give a cluster point. The squared graph defect has zero integral and remains zero in the limit. Continuous divided-difference kernels transport the scaled root deficits to the limit; the complex Euler limit identifies their exponential with the original transform.
-- source:
--   Kyprianou (2006), Corollary 6.19

import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
import Mathlib
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.admissibleConeCompactLimitV2 (positive : Bool) (mu : Measure (NNReal × Real))
    (h : IsAdmissibleWienerHopfFactor positive mu) :
    ∃ lam : FiniteMeasure (Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1),
      (∀ᵐ q ∂(lam : Measure (Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1)),
        (q.2.2 : Real)*(2-(q.1 : Real)-(q.2.1 : Real)) = 1-(q.1 : Real)) ∧
      ∀ (a b : Complex) (P Q G H : C(Set.Icc (0 : Real) 1,Complex)),
        (∀ x, P x - 1 = (↑(1-(x : Real)) : Complex)*G x) →
        (∀ x, Q x - 1 = (↑(1-(x : Real)) : Complex)*H x) →
        (∀ (x : Set.Icc (0 : Real) 1) (t : Real), 0 ≤ t →
          (x : Real) = Real.exp (-t) → P x = Complex.exp (-a*(t : Complex))) →
        (∀ (x : Set.Icc (0 : Real) 1) (t : Real), 0 ≤ t →
          (x : Real) = Real.exp (-t) → Q x = Complex.exp (-b*(t : Complex))) →
        (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-b*(↑(|z.2| : Real) : Complex)) ∂mu) =
          Complex.exp (∫ q, (↑(q.2.2 : Real) : Complex)*G q.1 +
            (↑(1-(q.2.2 : Real)) : Complex)*P q.1*H q.2.1 ∂(lam : Measure (Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1))) := by
  sorry
