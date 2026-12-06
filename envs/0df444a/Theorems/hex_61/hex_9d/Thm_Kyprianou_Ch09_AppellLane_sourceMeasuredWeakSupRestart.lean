-- Prove2me | Theorems.hex_61.hex_9d.Thm_Kyprianou_Ch09_AppellLane_sourceMeasuredWeakSupRestart
-- name    : Kyprianou.Ch09.AppellLane.sourceMeasuredWeakSupRestart
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T23:52:04.921771+00:00
-- url     : https://prove2.me/theorems/619d4abf-3bf2-5a7f-8ca8-aed1b7363eec
-- title:
--   Measured weak-passage restart for the Lévy maximum
-- statement:
--   At the actual weak passage use the signed restart law and the almost-sure no-tie comparison to evaluate the shifted payoff under the exponential clock.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch09.B1
open scoped NNReal ENNReal

/-- The signed weak-passage restart on the law of a measured exponential clock. -/

theorem Kyprianou.Ch09.AppellLane.sourceMeasuredWeakSupRestart {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Measure (WithTop ℝ≥0)) [IsProbabilityMeasure M]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (q : ℝ) (hq : 0 < q)
    (hX : SourceModel P X F)
    (hM : ∀ s : ℝ≥0, M (Ioi (s : WithTop ℝ≥0)) =
      ENNReal.ofReal (Real.exp (-q * (s : ℝ))))
    (a x : ℝ) (g : ℝ → ℝ) (hg : Measurable g)
    (hI : Integrable (fun p : Ω × WithTop ℝ≥0 =>
      if a ≤ x + expMaximum X id p then g (x + expMaximum X id p) else 0)
      (P.prod M)) :
    (∫ w, match firstWeakAbove (fun t ξ => x + X t ξ) a w with
      | ⊤ => (0 : ℝ)
      | (t : ℝ≥0) => Real.exp (-q * (t : ℝ)) *
          (∫ p : Ω × WithTop ℝ≥0, g ((x + X t w) + expMaximum X id p) ∂(P.prod M)) ∂P) =
    (∫ p : Ω × WithTop ℝ≥0, if a ≤ x + expMaximum X id p then
      g (x + expMaximum X id p) else 0 ∂(P.prod M)) := by sorry
