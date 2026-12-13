-- Prove2me | Theorems.hex_95.hex_df.Thm_KLP2012_Bridges_scaleMixtureNotZero
-- name    : KLP2012.Bridges.scaleMixtureNotZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:31:52.629406+00:00
-- url     : https://prove2.me/theorems/95dfb5fb-03e8-5f0b-9ade-ae4ab6a49f51
-- title:
--   A nonmonotone Lévy scale cannot have a zero mixing measure on negative exponential modes
-- statement:
--   A nonmonotone Lévy scale cannot have a zero mixing measure on negative exponential modes.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
open MeasureTheory Set Filter ProbabilityTheory AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem KLP2012.Bridges.scaleMixtureNotZero {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬X.HasMonotonePaths)
    (q p A : ℝ) (hp : 0≤p) (hA : 0<A) (hDom : ∀ θ>p,q<X.ψ θ)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) (μ : Measure ℝ)
    (hM : ∀ x>0,W x=A*Real.exp (p*x) - ∫ t in Ioi (0:ℝ), Real.exp (-x*t) ∂μ) :
    0<μ (Ioi 0)  := by sorry
