-- Prove2me | Theorems.hex_64.hex_36.Thm_Kyprianou_Ch10_LampertiRepair_unkilled_forward_has_shared_mechanism_full_law
-- name    : Kyprianou.Ch10.LampertiRepair.unkilled_forward_has_shared_mechanism_full_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:28:15.328437+00:00
-- url     : https://prove2.me/theorems/6436d2c3-b247-58a4-9593-8c76ee538ec0
-- title:
--   The actual un-killed forward Lamperti path has the original population law
-- statement:
--   The original-space forward theorem gives a population with the prescribed mechanism. Equality of full path laws follows from cumulant uniqueness.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.unkilled_forward_has_shared_mechanism_full_law {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    (X : Levy.PositiveJumpPaths Ω) (Y : CSBPRaw D) (T : Mechanism.Parameters)
    (hX : Levy.HasLevyLaw X)
    (hK : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hID : HasIdentifiedMechanism Y T)
    (x : Time) (hx : 0 < x) :
    (X.law (x : ℝ)).map (fun w : Ω => fun t : Time => lampertiForward X (fun _ => ⊤) w t) =
      (Y.law x).map (fun w : D => fun t : Time => Y.process t w) := by
  sorry
