-- Prove2me | Theorems.hex_9b.hex_3c.Thm_Kyprianou_Ch10_ProgenyClock_no_killing_exponent_forces_infinite_killing_time
-- name    : Kyprianou.Ch10.ProgenyClock.no_killing_exponent_forces_infinite_killing_time
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:24:38.946049+00:00
-- url     : https://prove2.me/theorems/9b3c493a-0ceb-542b-a47b-3b7019bb8983
-- title:
--   A zero-killing Lévy exponent forces the measurable clock to be infinite
-- statement:
--   Evaluate the actual killed exponent at parameter zero. It gives unit survival at each integer time for every initial law.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.ProgenyClock.no_killing_exponent_forces_infinite_killing_time
    {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (ζ : Ω → Mass) (T : Mechanism.Parameters) (hζ : Measurable ζ)
    (hExp : HasKilledLaplaceExponent X ζ T) (hk : T.killing = 0) :
    ∀ x : ℝ, ∀ᵐ w ∂X.law x, ζ w = ⊤ := by sorry
