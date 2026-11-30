-- Prove2me | Theorems.hex_bd.hex_8a.Thm_Loeffen2008_complete_monotone_density_barrier_optimal
-- name    : Loeffen2008.complete_monotone_density_barrier_optimal
-- status  : Open
-- author  : @WillR
-- created : 2026-11-29T20:37:09.046479+00:00
-- url     : https://prove2.me/theorems/bd8acae9-76d7-5207-b423-815d71dab260
-- title:
--   Loeffen (2008) Theorem 3: barrier optimality under completely monotone Levy density
-- statement:
--   Within the existing Avram model and standing assumptions, a completely monotone negative jump magnitude density gives a smooth scale function with strictly convex derivative and optimal classical barrier policy. Strict convexity identifies the first and last minimisers.
-- source:
--   Loeffen (2008), Theorem 3, arXiv:0811.1862; existing Avram model scope.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.complete_monotone_density_barrier_optimal
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (μ : ℝ → ℝ) (hμ : ContDiffOn ℝ ⊤ μ (Ioi 0))
    (hcm : ∀ (n : ℕ) (x : ℝ), 0 < x →
      0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n μ (Ioi 0) x)
    (hdensity : X.ν = volume.withDensity
      (fun z : ℝ => if z < 0 then ENNReal.ofReal (μ (-z)) else 0)) :
    ContDiffOn ℝ ⊤ W (Ioi 0) ∧
      StrictConvexOn ℝ (Ioi 0) (deriv W) ∧
      cstar W < ⊤ ∧
      ∀ x : ℝ, 0 ≤ x →
        IsAdmissible X x (barrierStrategy X x (cstar W).toReal) ∧
        valueFunction X q x = ENNReal.ofReal (vcstar W x) := by sorry
