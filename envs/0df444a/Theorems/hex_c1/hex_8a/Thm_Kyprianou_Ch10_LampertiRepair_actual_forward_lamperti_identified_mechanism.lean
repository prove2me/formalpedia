-- Prove2me | Theorems.hex_c1.hex_8a.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_lamperti_identified_mechanism
-- name    : Kyprianou.Ch10.LampertiRepair.actual_forward_lamperti_identified_mechanism
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:53:29.289224+00:00
-- url     : https://prove2.me/theorems/c18a7904-86c6-5976-a188-00eb19f7b31e
-- title:
--   The actual forward Lamperti population has the prescribed branching mechanism
-- statement:
--   Transfer the affine characteristic identity along original-law all-time agreement, pass to zero parameter, and retain the full cumulant ODE.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_forward_lamperti_identified_mechanism {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hK : HasKilledLaplaceExponent X kill T)
    (hψ : Continuous (fun z : ℝ => Mechanism.psi T z.toNNReal))
    (hConvex : ConvexOn ℝ (Ici 0) (fun z : ℝ => Mechanism.psi T z.toNNReal))
    (hGrowth : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Time, -Mechanism.psi T q ≤ C * (1 + (q : ℝ)))
    (hJoint : Measurable (fun z : Time × Ω => lampertiForward X kill z.2 z.1))
    (hRight : ∀ w t, ContinuousWithinAt (lampertiForward X kill w) (Ici t) t)
    (hExp : ∀ x : Time, 0 < x → Killing.HasExponentialKilling (X.law x) kill T.killing)
    (Y : CSBPRaw Ω) (hLaw : ∀ x : Time, Y.law x = X.law (x : ℝ))
    (hRead : ∀ x : Time, 0 < x → ∀ᵐ w ∂X.law (x : ℝ),
      ∀ t : Time, Y.process t w = lampertiForward X kill w t)
    (hZero : ∀ᵐ w ∂Y.law 0, ∀ t : Time, Y.process t w = 0) :
    HasIdentifiedMechanism Y T := by
  sorry
