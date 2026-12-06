-- Prove2me | Theorems.hex_ba.hex_be.Thm_Kyprianou_Ch09_B1_sourceBVGoodPathsV1
-- name    : Kyprianou.Ch09.B1.sourceBVGoodPathsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T20:20:41.57966+00:00
-- url     : https://prove2.me/theorems/babe7d2e-152b-5d11-bddd-b7917f40d177
-- title:
--   Measurable coordinates and bounded path data for an actual bounded-variation source
-- statement:
--   On the genuine bounded-variation Lévy source, each coordinate is measurable, and on one full-measure event the paths are right-continuous and their maxima on compact intervals are finite.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.Topology.Instances.NNReal.Lemmas
set_option autoImplicit false
open MeasureTheory Filter Set Topology
open scoped NNReal
open Kyprianou.Ch09.B1

/-- Valid path and coordinate-measurability data for the actual
bounded-variation source, without asserting the entire raw path
space is a space of càdlàg paths. -/

theorem Kyprianou.Ch09.B1.sourceBVGoodPathsV1 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ)
    (ψ : ℝ → ℝ) (d : ℝ) (S : ℝ≥0 → Ω → ℝ) (J : Measure ℝ)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S J) :
    (∀ t, Measurable (X t)) ∧
      (∀ᵐ w ∂P, X 0 w = 0 ∧
        (∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) ∧
        (∀ t, BddAbove ((fun s => X s w) '' Icc 0 t))) := by sorry
