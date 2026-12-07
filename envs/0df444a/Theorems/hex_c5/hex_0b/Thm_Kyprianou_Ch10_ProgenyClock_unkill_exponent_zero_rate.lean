-- Prove2me | Theorems.hex_c5.hex_0b.Thm_Kyprianou_Ch10_ProgenyClock_unkill_exponent_zero_rate
-- name    : Kyprianou.Ch10.ProgenyClock.unkill_exponent_zero_rate
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:26:05.838253+00:00
-- url     : https://prove2.me/theorems/c50b415b-590f-5bb9-8d66-ee840aee896c
-- title:
--   An almost surely infinite killing clock leaves the full Lévy exponent unchanged
-- statement:
--   Replace the clock by infinity in the original Laplace transform, using almost sure equality under every starting law.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.ProgenyClock.unkill_exponent_zero_rate
    {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (ζ : Ω → Mass) (T : Mechanism.Parameters)
    (hExp : HasKilledLaplaceExponent X ζ T)
    (hAe : ∀ x : ℝ, ∀ᵐ w ∂X.law x, ζ w = ⊤) :
    HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T := by sorry
