-- Prove2me | Theorems.hex_da.hex_ea.Thm_RefractedLevy2010_Bridges_refractedPathsHaveNoPositiveJumps
-- name    : RefractedLevy2010.Bridges.refractedPathsHaveNoPositiveJumps
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:44:42.441487+00:00
-- url     : https://prove2.me/theorems/daea40b3-b12b-592e-9100-aaf3fe3e8454
-- title:
--   The refraction correction does not change the signs of jumps
-- statement:
--   The integral feedback correction is continuous, so each left limit differs from the driving left limit by the same continuous correction as the current value.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.refractedPathsHaveNoPositiveJumps {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (δ b x : ℝ)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ l : ℝ, 0 < t →
      Tendsto (fun s => U s ω) (𝓝[<] t) (𝓝 l) → U t ω ≤ l  := by sorry
