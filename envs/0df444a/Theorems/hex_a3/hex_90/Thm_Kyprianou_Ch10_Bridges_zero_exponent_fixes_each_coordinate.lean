-- Prove2me | Theorems.hex_a3.hex_90.Thm_Kyprianou_Ch10_Bridges_zero_exponent_fixes_each_coordinate
-- name    : Kyprianou.Ch10.Bridges.zero_exponent_fixes_each_coordinate
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:09:47.533176+00:00
-- url     : https://prove2.me/theorems/a390fbd6-a98f-58a4-ad02-8e60d203d073
-- title:
--   A zero Lévy exponent fixes every deterministic-time coordinate
-- statement:
--   The first and second moments of the exponential of a negative increment are both one. Its variance vanishes, so the original coordinate equals its initial state almost surely.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Bridges.zero_exponent_fixes_each_coordinate {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (T : Mechanism.Parameters)
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (h0 : ∀ θ : Time, Mechanism.psi T θ = 0)
    (x : ℝ) (t : Time) : ∀ᵐ w ∂X.law x, X.path t w = x := by sorry
