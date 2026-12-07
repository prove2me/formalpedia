-- Prove2me | Theorems.hex_a1.hex_d1.Thm_Kyprianou_Ch10_LampertiRepair_restored_path_retains_independent_killing
-- name    : Kyprianou.Ch10.LampertiRepair.restored_path_retains_independent_killing
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T18:17:56.070017+00:00
-- url     : https://prove2.me/theorems/a1d199dd-0f3e-52de-801f-72df11fff1a1
-- title:
--   The restored Lévy path retains the independent killing clock
-- statement:
--   At each strictly positive finite cut the independent stationary future gives the original full path law; the infinite cut is unchanged. Integrating sections over the original killing law preserves its product with that full path law.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.restored_path_retains_independent_killing {D F : Type} [MeasurableSpace D] [MeasurableSpace F]
    (P : Measure D) (Q : Measure F) (E : Measure Mass)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure E]
    (X : Time → D → ℝ) (Z : Time × F → ℝ)
    (hX : ∀ t, Measurable (X t)) (hZ : Measurable Z)
    (hZero : ∀ᵐ c ∂E, c ≠ 0)
    (hPast : ∀ a : Time, IndepFun (fun w t => X (min t a) w)
      (fun w t => X (a+t) w - X a w) P)
    (hFuture : ∀ a : Time, P.map (fun w t => X (a+t) w - X a w) =
      Q.map (fun w t => Z (t,w)))
    (mk : Mass × (D × F) → Time → ℝ) (hmk : Measurable mk)
    (hFin : ∀ s : Time, 0 < s → ∀ᵐ p ∂P.prod Q,
      mk ((s : Mass),p) = fun t => if t < s then X t p.1 else X s p.1 + Z (t-s,p.2))
    (hInf : ∀ᵐ p ∂P.prod Q, mk (⊤,p) = fun t => X t p.1) :
    (E.prod (P.prod Q)).map (fun p => (p.1,mk p)) =
      E.prod (P.map (fun w t => X t w)) := by
  sorry
