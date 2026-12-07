-- Prove2me | Theorems.hex_b8.hex_89.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_residual_clock_joint_law
-- name    : Kyprianou.Ch10.LampertiRepair.actual_forward_residual_clock_joint_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T17:48:47.810266+00:00
-- url     : https://prove2.me/theorems/b88976d4-10f8-5568-bdd5-b4580717718a
-- title:
--   The actual forward residual killing clock factors with the stopped history and future
-- statement:
--   Start from the joint stopped path and independent killing product. Restrict to survival and apply the exponential residual-clock product identity.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem Kyprianou.Ch10.LampertiRepair.actual_forward_residual_clock_joint_law {Ω S : Type} [m : MeasurableSpace Ω] [MeasurableSpace S]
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
    let H' := fun w => ((θ w).toNNReal,H w)
    let P := X.law x
    let Q := P.map (fun w t => X.path 0 w - X.path t w)
    let R := P.restrict (B ∩ {w | θ w ≠ ⊤})
    let E := P.map kill
    (R.restrict {w | ((θ w).toNNReal : Mass) < kill w}).map
      (fun w => ((H' w,V w), kill w - ((θ w).toNNReal : Mass))) =
       (((R.map H').withDensity (fun p => ENNReal.ofReal
         (Real.exp (-((T.killing : ℝ) * (p.1 : ℝ)))))).prod Q).prod E := by
  sorry
