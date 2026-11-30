-- Prove2me | Theorems.hex_b3.hex_96.Thm_Kyprianou_Ch04_exercise45PhysicalMarkBorelV1
-- name    : Kyprianou.Ch04.exercise45PhysicalMarkBorelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:17:06.113661+00:00
-- url     : https://prove2.me/theorems/b39674d1-0fdc-4806-bfdf-a0dab3dc1a68
-- title:
--   Universal Borel functional for the signed physical jump integral
-- statement:
--   On cadlag paths and integrable mark windows, the physical signed jump integral is given by a universal measurable path functional.
-- source:
--   Kyprianou Exercise 4.5

import Mathlib
import Definitions.hex_32.hex_aa.Def_Kyprianou_Ch04_Exercise4_5CertificationV3
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Classical
set_option autoImplicit false

/-- The signed physical jump integral is a universal Borel path functional on finite integrable windows. -/
theorem Kyprianou.Ch04.exercise45PhysicalMarkBorelV1 (T : NNReal) (B : Set ℝ) (hB : MeasurableSet B) (h0 : 0 ∉ B) :
    ∃ G : (NNReal → ℝ) → ℝ, Measurable G ∧
      ∀ (f l : NNReal → ℝ),
        (∀ t, ContinuousWithinAt f (Ici t) t) →
        (∀ t, 0 < t → Tendsto f (nhdsWithin t (Iio t)) (nhds (l t))) →
        IntegrableOn Prod.snd (Icc (0 : ℝ) (T : ℝ) ×ˢ B)
          (Kyprianou.Ch04.pathJumpMeasure (fun t (_ : Unit) => f t)
            (fun t (_ : Unit) => l t) ()) →
        G f = ∫ z in Icc (0 : ℝ) (T : ℝ) ×ˢ B, z.2
          ∂(Kyprianou.Ch04.pathJumpMeasure (fun t (_ : Unit) => f t)
            (fun t (_ : Unit) => l t) ()) := by
  sorry
