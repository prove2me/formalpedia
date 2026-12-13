-- Prove2me | Theorems.hex_bf.hex_94.Thm_RefractedLevy2010_Bridges_compoundApproximationExponentLimit
-- name    : RefractedLevy2010.Bridges.compoundApproximationExponentLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:31:26.543906+00:00
-- url     : https://prove2.me/theorems/bf941a9e-badd-5f1d-be25-b6d06acb43b7
-- title:
--   Combined positive Laplace exponents converge to the exact source exponent
-- statement:
--   Combined positive Laplace exponents converge to the exact source exponent.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.compoundApproximationExponentLimit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (r : ℕ → ℝ) (hr : ∀ n,0≤r n) (hR : Tendsto r atTop (𝓝 0))
    (v : ℕ → ℕ) (hv : ∀ n,0<v n) (hV : Tendsto v atTop atTop)
    (θ : ℝ) (hθ : 0≤θ) :
    Tendsto (fun n =>
      laplaceExponent X.c 0 (X.ν.restrict (Iic (-r n))) θ +
        (v n:ℝ)^2*(Real.exp (-(X.σ/(v n:ℝ))*θ)-1+(X.σ/(v n:ℝ))*θ)) atTop (𝓝 (X.ψ θ))  := by sorry
