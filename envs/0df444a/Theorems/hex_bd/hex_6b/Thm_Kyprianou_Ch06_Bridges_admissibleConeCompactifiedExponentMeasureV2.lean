-- Prove2me | Theorems.hex_bd.hex_6b.Thm_Kyprianou_Ch06_Bridges_admissibleConeCompactifiedExponentMeasureV2
-- name    : Kyprianou.Ch06.Bridges.admissibleConeCompactifiedExponentMeasureV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:29:14.519311+00:00
-- url     : https://prove2.me/theorems/bd6b08e2-0a4f-5fbd-a7d5-83eeb3b50afd
-- title:
--   Compactified signed-cone exponent measure from iid roots
-- statement:
--   Weight each iid convolution root by its scaled combined Laplace deficit. Map to the compact cube retaining the two exponential coordinates and the fraction of the deficit attributable to the first coordinate. Uniform mass bounds give a weak cluster point; the continuous graph identity persists. Test it with continuous divided-difference kernels, whose integrals are exactly the scaled root transform deficits. The complex Euler limit and the exact mixed convolution power identities yield the compactified exponent formula.
-- source:
--   Kyprianou (2006), Corollary 6.19

import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
import Mathlib
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.admissibleConeCompactifiedExponentMeasureV2 (positive : Bool) (mu : Measure (NNReal × Real))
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
