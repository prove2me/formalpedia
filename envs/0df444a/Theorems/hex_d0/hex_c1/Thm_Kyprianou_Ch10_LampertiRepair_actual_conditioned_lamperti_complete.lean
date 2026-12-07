-- Prove2me | Theorems.hex_d0.hex_c1.Thm_Kyprianou_Ch10_LampertiRepair_actual_conditioned_lamperti_complete
-- name    : Kyprianou.Ch10.LampertiRepair.actual_conditioned_lamperti_complete
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:21:02.241772+00:00
-- url     : https://prove2.me/theorems/d0c1235d-5cd3-523f-895c-25035a39d083
-- title:
--   Both actual conditioned Lamperti clocks have the stated path laws
-- statement:
--   The genuine two-way conditioned Lamperti time change holds on the actual driver and population histories. The forward law uses comparison with the original unconditioned population; the reverse law uses finite reciprocal clocks and measurable inversion on the right-continuous population version.
-- source:
--   Kyprianou (2006), Chapter 10, Lemma 10.14.

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning)
open Kyprianou.Ch10.StageDConditioning (IsPopulationConditioning levyDensity levyNaturalPast)
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_conditioned_lamperti_complete
    {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    (X : Levy.PositiveJumpPaths Ω) (Y : CSBPRaw D) (T : Mechanism.Parameters)
    (hX : Levy.HasLevyLaw X)
    (hK : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hID : HasIdentifiedMechanism Y T)
    (x : Time) (hx : 0 < x)
    (CX : Conditioning.CandidateLaw Ω) (CY : Conditioning.CandidateLaw D)
    (hCX : IsLevyConditioning X x CX) (hCY : IsPopulationConditioning Y 0 x CY)
    (hQX : Conditioning.HasConditionedProbability CX)
    (hQY : Conditioning.HasConditionedProbability CY)
    (hYC : ∀ᵐ w ∂CY.tilted, ∀ t : Time, ContinuousWithinAt (fun s => Y.process s w) (Ici t) t) :
    (CX.tilted.map (fun w : Ω => fun t : Time =>
      ENNReal.ofReal (X.path (Clock.inverse (Clock.reciprocal X.path w) (t : Mass)).toNNReal w)) =
       CY.tilted.map (fun w : D => fun t : Time => Y.process t w)) ∧
    (CY.tilted.map (fun w : D => fun t : Time => encodeKilled (lampertiReverse Y w t)) =
      CX.tilted.map (fun w : Ω => fun t : Time =>
        encodeKilled (Killing.atLifetime X.path (Levy.firstStrictNegative X.path) t w))) := by
  sorry
