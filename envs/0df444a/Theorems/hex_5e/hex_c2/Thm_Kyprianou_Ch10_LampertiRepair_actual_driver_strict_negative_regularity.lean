-- Prove2me | Theorems.hex_5e.hex_c2.Thm_Kyprianou_Ch10_LampertiRepair_actual_driver_strict_negative_regularity
-- name    : Kyprianou.Ch10.LampertiRepair.actual_driver_strict_negative_regularity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:49:43.377164+00:00
-- url     : https://prove2.me/theorems/5ec29da9-efcd-5a29-bcb0-cebc236590f9
-- title:
--   The nonmonotone reflected driver enters the negative half-line immediately
-- statement:
--   Apply the actual upward-passage transform to the reflected path at level zero. Its discounted test equals one, forcing the actual strict negative passage to be zero.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Filter MeasureTheory ProbabilityTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_driver_strict_negative_regularity {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (L : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (X : Time → Ω → ℝ) (hX : ∀ t w, L.X t w = -X t w)
    (hHit : Measurable (Levy.firstStrictNegative X))
    (hNo : ¬ (∀ᵐ w ∂P, Monotone (fun t => X t w))) :
    ∀ᵐ w ∂P, Levy.firstStrictNegative X w = 0 := by sorry
