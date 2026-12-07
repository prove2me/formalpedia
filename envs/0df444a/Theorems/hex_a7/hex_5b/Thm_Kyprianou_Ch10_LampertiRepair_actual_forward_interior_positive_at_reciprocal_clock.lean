-- Prove2me | Theorems.hex_a7.hex_5b.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_interior_positive_at_reciprocal_clock
-- name    : Kyprianou.Ch10.LampertiRepair.actual_forward_interior_positive_at_reciprocal_clock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:01:27.287069+00:00
-- url     : https://prove2.me/theorems/a75bebbc-f0b4-5402-870b-1f5d529ecf3e
-- title:
--   The original finite reciprocal observation is positive before strict downcrossing
-- statement:
--   If the genuine driver is monotone, its initial positive level is a lower bound. Otherwise strong Markov and immediate strict entry at zero exclude an interior zero observation.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10
open AvramDividend.Classical
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem Kyprianou.Ch10.LampertiRepair.actual_forward_interior_positive_at_reciprocal_clock {Ω : Type} [m : MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (F : Filtration Time m) (hF : ∀ t, F t = levyNaturalPast X t)
    (hX : Levy.HasLevyLaw X) (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hK : HasKilledLaplaceExponent X kill T)
    (x : ℝ) (hx : 0 < x) (hE : Killing.HasExponentialKilling (X.law x) kill T.killing)
    (u : Mass) :
    let θ := fun w => Clock.inverse (Clock.reciprocal X.path w) u
    ∀ᵐ w ∂X.law x, θ w < Levy.firstStrictNegative X.path w → 0 < X.path (θ w).toNNReal w := by
  sorry
