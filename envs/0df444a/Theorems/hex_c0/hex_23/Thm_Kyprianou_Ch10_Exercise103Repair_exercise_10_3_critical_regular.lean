-- Prove2me | Theorems.hex_c0.hex_23.Thm_Kyprianou_Ch10_Exercise103Repair_exercise_10_3_critical_regular
-- name    : Kyprianou.Ch10.Exercise103Repair.exercise_10_3_critical_regular
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T04:53:17.016616+00:00
-- url     : https://prove2.me/theorems/c0230f76-edff-59f0-8f17-114904296b5a
-- title:
--   The critical conditioned population escapes to infinity
-- statement:
--   Assume actual right-continuous paths also under the tilted law. The survival infimum and dyadic lower bounds force escape, while the critical tilted law has unit mass.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity)
open Kyprianou.Ch10.StageDConditioning (IsPopulationConditioning populationDensity)

theorem Kyprianou.Ch10.Exercise103Repair.exercise_10_3_critical_regular {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (hCd : HasCadlagPaths Y) (hT : HasIdentifiedMechanism Y T) (hk : T.killing = 0)
    (hcrit : HasRightSlope (Mechanism.psi T) (0 : EReal))
    (hg : MechanismGrows T) (hG : GreyAtInfinity T)
    (x : Time) (hx : 0 < x) (C : Conditioning.CandidateLaw Ω)
    (hC : IsPopulationConditioning Y 0 x C)
    (hRC : ∀ᵐ w ∂C.tilted, ∀ t : Time,
      Tendsto (fun s : Time => Y.process s w) (nhdsWithin t (Ici t)) (nhds (Y.process t w))) :
    C.tilted {w | Tendsto (fun t : Time => Y.process t w) atTop (nhds ⊤)} = 1 := by sorry
