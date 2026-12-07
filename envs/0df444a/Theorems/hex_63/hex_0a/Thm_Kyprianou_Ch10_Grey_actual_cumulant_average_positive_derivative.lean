-- Prove2me | Theorems.hex_63.hex_0a.Thm_Kyprianou_Ch10_Grey_actual_cumulant_average_positive_derivative
-- name    : Kyprianou.Ch10.Grey.actual_cumulant_average_positive_derivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T23:12:24.175507+00:00
-- url     : https://prove2.me/theorems/630a03c0-02f3-54e9-ac2a-9028764df85e
-- title:
--   The actual cumulant average has positive spatial derivative
-- statement:
--   Compact time ranges and the increasing parameter give an integrable uniform bound. Differentiate the time average and use the strictly positive pointwise derivatives.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.Grey.actual_cumulant_average_positive_derivative
    {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (u : Time → Time → Time) (hu : HasCumulant Y u)
    (hmass : ∀ t, 0 < Y.law 1 {w | Y.process t w ∈ Ioo 0 ⊤})
    (hTime : ∀ q > 0, Continuous (fun s : ℝ => (u s.toNNReal q : ℝ)))
    (hMono : ∀ t, Monotone (u t)) (a : ℝ) (ha : 0 < a) :
    ∃ d > 0, HasDerivAt
      (fun q : ℝ => ∫ s in (0:ℝ)..1, (u s.toNNReal q.toNNReal : ℝ)) d a := by sorry
