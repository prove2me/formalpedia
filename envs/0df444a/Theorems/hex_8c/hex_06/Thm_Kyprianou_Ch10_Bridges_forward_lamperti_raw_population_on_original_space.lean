-- Prove2me | Theorems.hex_8c.hex_06.Thm_Kyprianou_Ch10_Bridges_forward_lamperti_raw_population_on_original_space
-- name    : Kyprianou.Ch10.Bridges.forward_lamperti_raw_population_on_original_space
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T00:10:34.55648+00:00
-- url     : https://prove2.me/theorems/8c063e82-564d-57b6-b586-07efffe5bf36
-- title:
--   The measurable forward Lamperti path gives a raw population on the original space
-- statement:
--   Keep every initial probability law. From positive mass use the exact clock construction and its initial value; for zero starting height choose the absorbed zero path.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.forward_lamperti_raw_population_on_original_space {Ω : Type} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X)
    (ζ : Ω → Mass) (hζ : Measurable ζ) (q : Time)
    (hζlaw : ∀ x : Time, 0 < x → Killing.HasExponentialKilling (X.law (x : ℝ)) ζ q)
    (hJ : Measurable fun p : Time × Ω => X.path p.1 p.2)
    (hf : Measurable fun w t => lampertiForward X ζ w t) :
    ∃ Y : CSBPRaw Ω,
      (∀ x : Time, Y.law x = X.law (x : ℝ)) ∧
      (∀ x : Time, 0 < x → ∀ᵐ w ∂X.law (x : ℝ),
        ∀ t : Time, Y.process t w = lampertiForward X ζ w t) ∧
      ∀ t (w : Ω), X.path 0 w ≤ 0 → Y.process t w = 0 := by sorry
