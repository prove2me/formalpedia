-- Prove2me | Theorems.hex_b5.hex_fb.Thm_Kyprianou_Ch10_Exercise102Repair_levy_conditioned_occupation_from_killed_density
-- name    : Kyprianou.Ch10.Exercise102Repair.levy_conditioned_occupation_from_killed_density
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T23:38:42.375132+00:00
-- url     : https://prove2.me/theorems/b5fbe60a-38d5-5367-aaac-9893eec1950f
-- title:
--   The conditioned Lévy occupation density is the harmonic weighting of the killed density
-- statement:
--   Identify the actual finite-history test law, integrate over strictly positive time, and transfer through the killed occupation measure.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch08 (positiveTimeLebesgue)
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning)
set_option autoImplicit false

theorem Kyprianou.Ch10.Exercise102Repair.levy_conditioned_occupation_from_killed_density {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X)
    (hJ : Measurable (fun p : Time × Ω => X.path p.1 p.2))
    (x : Time) (hx : 0 < x) (C : Conditioning.CandidateLaw Ω)
    (hC : IsLevyConditioning X x C) [SFinite C.tilted]
    (d : ℝ → ℝ) (hd : Measurable d)
    (hk : ∀ A : Set ℝ, MeasurableSet A →
        (∫⁻ t : Time, (X.law (x : ℝ)) {w | (t : Mass) < Levy.firstStrictNegative X.path w ∧
          X.path t w ∈ A} ∂positiveTimeLebesgue) =
        ∫⁻ y in A ∩ Ici (0 : ℝ), ENNReal.ofReal (d y))
    (B : Set ℝ) (hB : MeasurableSet B) :
    (∫⁻ t in Ici (0 : ℝ), C.tilted {w | X.path (Real.toNNReal t) w ∈ B}) =
        ∫⁻ y in B ∩ Ici (0 : ℝ), ENNReal.ofReal ((y / (x : ℝ))*d y) := by sorry
