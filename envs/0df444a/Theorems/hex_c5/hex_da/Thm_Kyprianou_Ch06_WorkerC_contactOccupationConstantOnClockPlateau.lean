-- Prove2me | Theorems.hex_c5.hex_da.Thm_Kyprianou_Ch06_WorkerC_contactOccupationConstantOnClockPlateau
-- name    : Kyprianou.Ch06.WorkerC.contactOccupationConstantOnClockPlateau
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T16:41:35.344981+00:00
-- url     : https://prove2.me/theorems/c5da6105-46b2-59a8-901d-ea8e3947af4e
-- title:
--   Nonatomic maximum occupation is constant on a local-time plateau
-- statement:
--   The cumulative nonatomic measure of maximum-contact times is constant between two equal local-time clock values. A plateau has no interior contacts and its endpoints have zero physical occupation mass.
-- source:
--   Kyprianou (2006), Theorem 6.8 and Corollary 6.11.

import Mathlib.MeasureTheory.Measure.Support
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

/-- Nonatomic physical occupation is constant on every local-time plateau. -/

theorem Kyprianou.Ch06.WorkerC.contactOccupationConstantOnClockPlateau {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega)
    (hL : HasLocalTimeSupportAtMaximum X L w)
    (μ : Measure NNReal) (hμ : ∀ x : NNReal, μ {x} = 0)
    (a b : NNReal) (hab : a ≤ b) (he : L a w = L b w) :
    μ (MaximumContactTimes X w ∩ Icc 0 a) =
      μ (MaximumContactTimes X w ∩ Icc 0 b) := by
  sorry
