-- Prove2me | Theorems.hex_d4.hex_ad.Thm_RefractedLevy2010_Bridges_shiftedDerivativeTailConvergence
-- name    : RefractedLevy2010.Bridges.shiftedDerivativeTailConvergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:46:58.611385+00:00
-- url     : https://prove2.me/theorems/d4adbc7a-92dd-5154-89bb-4af9aa307666
-- title:
--   Shifted scale derivative tails converge above the fixed tilt
-- statement:
--   Use the derivative tail formula, convergence of the scale point value and the varying-weight scale tails.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.shiftedDerivativeTailConvergence {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ) (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (hXn : ∀ n, ¬ ((Xn n).BoundedVariation ∧ (Xn n).drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (Wn : ℕ → ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hWn : ∀ n, IsScaleFunction (Xn n) q (Wn n))
    (r b y : ℝ) (rn : ℕ → ℝ) (hr : 0 < r) (hy : y ≤ b)
    (hR : Tendsto rn atTop (𝓝 r))
    (hI : IntegrableOn (fun s => Real.exp (-r*s)*W s) (Ioi (b-y)))
    (hIn : ∀ᶠ n in atTop, IntegrableOn (fun s => Real.exp (-rn n*s)*Wn n s) (Ioi (b-y)))
    (hWt : Tendsto (fun n => tailLaplace (Wn n) (rn n) (b-y))
      atTop (𝓝 (tailLaplace W r (b-y))))
    (hWb : Tendsto (fun n => Wn n (b-y)) atTop (𝓝 (W (b-y)))) :
    Tendsto (fun n => tailLaplace (fun s => deriv (Wn n) (s-y)) (rn n) b)
      atTop (𝓝 (tailLaplace (fun s => deriv W (s-y)) r b))  := by sorry
