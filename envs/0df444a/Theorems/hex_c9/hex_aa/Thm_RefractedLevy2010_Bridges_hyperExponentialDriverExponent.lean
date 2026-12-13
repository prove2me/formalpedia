-- Prove2me | Theorems.hex_c9.hex_aa.Thm_RefractedLevy2010_Bridges_hyperExponentialDriverExponent
-- name    : RefractedLevy2010.Bridges.hyperExponentialDriverExponent
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:43:18.120485+00:00
-- url     : https://prove2.me/theorems/c9aab81d-95f8-53b7-ba69-f43f36af5ef9
-- title:
--   Actual driver exponent for a hyperexponential Lévy density
-- statement:
--   Evaluate the mixture Laplace transform and the finite total intensity; absorb the compensated part into the actual bounded-variation drift.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal BigOperators Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.hyperExponentialDriverExponent {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    {n : ℕ} (c l : ℝ) (A α : Fin (n+1) → ℝ)
    (hl : 0 < l) (hA : ∀ i, 0 < A i) (hα : ∀ i, 0 < α i)
    (hsum : ∑ i, A i = 1) (hBV : X.BoundedVariation) (hc : X.drift = c)
    (hν : X.ν = volume.withDensity (fun y : ℝ => if y < 0 then
      ENNReal.ofReal (l*∑ i,A i*α i*Real.exp (α i*y)) else 0)) :
    ∀ θ ≥ (0:ℝ), X.ψ θ = hyperExponent c l A α θ  := by sorry
