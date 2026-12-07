-- Prove2me | Theorems.hex_99.hex_c8.Thm_Kyprianou_Ch10_LampertiRepair_actual_finite_observed_raw_future_product
-- name    : Kyprianou.Ch10.LampertiRepair.actual_finite_observed_raw_future_product
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T17:51:44.148844+00:00
-- url     : https://prove2.me/theorems/99c8f5ef-c2f5-5e61-bcf4-92989704b793
-- title:
--   Past observations and future increments factor at the finite actual clock
-- statement:
--   Use the stopped full-future law and restrict it to the event that the actual clock is finite.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem Kyprianou.Ch10.LampertiRepair.actual_finite_observed_raw_future_product {Ω S : Type} [m : MeasurableSpace Ω] [MeasurableSpace S]
    (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (x : ℝ) (u : Mass) (F : Filtration Time m) (hF : ∀ t, F t = levyNaturalPast X t)
    (hX : Levy.HasLevyLaw X) (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hE : Killing.HasExponentialKilling (X.law x) kill T.killing)
    (hK : HasKilledLaplaceExponent X kill T)
    (hθ : IsStoppingTime F.rightCont (fun w => Clock.inverse (Clock.reciprocal X.path w) u))
    (B : Set Ω) (H : Ω → S) (hB : MeasurableSet[hθ.measurableSpace] B)
    (hH : Measurable[hθ.measurableSpace] H) :
    let θ := fun w => Clock.inverse (Clock.reciprocal X.path w) u
    let V := fun w t => X.path (θ w).toNNReal w - X.path ((θ w).toNNReal+t) w
    let Q := (X.law x).map (fun w t => X.path 0 w - X.path t w)
    let R := (X.law x).restrict (B ∩ {w | θ w ≠ ⊤})
    R.map (fun w => (H w,V w)) = (R.map H).prod Q := by
  sorry
