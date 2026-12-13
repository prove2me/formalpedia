-- Prove2me | Theorems.hex_62.hex_a1.Thm_RefractedLevy2010_Bridges_tiltedScalePositiveLimit
-- name    : RefractedLevy2010.Bridges.tiltedScalePositiveLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:56:35.80863+00:00
-- url     : https://prove2.me/theorems/62a1454e-c25b-560b-952e-94e16784a54e
-- title:
--   The positive-discount tilted scale has a finite positive large-level limit
-- statement:
--   Use convexity to bound the scale Laplace transform at a small offset above the root, then use monotonicity and positivity of the tilted scale.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Order.MonotoneConvergence

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 500000

theorem RefractedLevy2010.Bridges.tiltedScalePositiveLimit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 < q) (p : ℝ) (hp : IsRoot X.ψ q p)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hMon : Monotone (fun x : ℝ => Real.exp (-p*x)*W x)) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun x : ℝ => Real.exp (-p*x)*W x) atTop (𝓝 L) ∧
      ∀ x : ℝ, Real.exp (-p*x)*W x ≤ L  := by sorry
