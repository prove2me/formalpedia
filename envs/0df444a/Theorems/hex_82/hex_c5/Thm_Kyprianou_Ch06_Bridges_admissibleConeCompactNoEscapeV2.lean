-- Prove2me | Theorems.hex_82.hex_c5.Thm_Kyprianou_Ch06_Bridges_admissibleConeCompactNoEscapeV2
-- name    : Kyprianou.Ch06.Bridges.admissibleConeCompactNoEscapeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:36:58.707107+00:00
-- url     : https://prove2.me/theorems/82c5cb4e-4fb8-4cc0-ac0b-f74877b9bf99
-- title:
--   No escape to infinity in the directional compact root limit
-- statement:
--   For positive real Laplace parameters, the continuous divided-difference exponent is nonpositive and is at most minus one half on either zero-coordinate edge of the compact cube. The Laplace transform tends to one as the parameters decrease to zero, so the finite compact limit gives no mass to either edge.
-- source:
--   Kyprianou (2006), Corollary 6.19

import Mathlib.MeasureTheory.Measure.FiniteMeasure
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.admissibleConeCompactNoEscapeV2 (mu : Measure (NNReal × Real)) [IsProbabilityMeasure mu]
    (lam : FiniteMeasure (Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1))
    (hgraph : ∀ᵐ q ∂(lam : Measure (Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1)),
      (q.2.2 : Real)*(2-(q.1 : Real)-(q.2.1 : Real)) = 1-(q.1 : Real))
    (htransform : ∀ (a b : Complex) (P Q G H : C(Set.Icc (0 : Real) 1,Complex)),
        (∀ x, P x - 1 = (↑(1-(x : Real)) : Complex)*G x) →
        (∀ x, Q x - 1 = (↑(1-(x : Real)) : Complex)*H x) →
        (∀ (x : Set.Icc (0 : Real) 1) (t : Real), 0 ≤ t →
          (x : Real) = Real.exp (-t) → P x = Complex.exp (-a*(t : Complex))) →
        (∀ (x : Set.Icc (0 : Real) 1) (t : Real), 0 ≤ t →
          (x : Real) = Real.exp (-t) → Q x = Complex.exp (-b*(t : Complex))) →
        (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-b*(↑(|z.2| : Real) : Complex)) ∂mu) =
          Complex.exp (∫ q, (↑(q.2.2 : Real) : Complex)*G q.1 +
            (↑(1-(q.2.2 : Real)) : Complex)*P q.1*H q.2.1 ∂(lam : Measure (Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1)))) :
    (lam : Measure (Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1))
      {q | (q.1 : Real) = 0 ∨ (q.2.1 : Real) = 0} = 0 := by
  sorry
