-- Prove2me | Theorems.hex_87.hex_9a.Thm_Loeffen2008_Full_erlang_barrier_locations
-- name    : Loeffen2008.Full.erlang_barrier_locations
-- status  : Proved
-- author  : @queelius
-- created : 2026-12-01T04:44:05.051334+00:00
-- url     : https://prove2.me/theorems/879a2ab9-7726-5e63-b7dd-87e27ef9eb23
-- title:
--   Certified derivative minima in Loeffen’s two Erlang-2 examples
-- statement:
--   For the two spectrally negative Lévy models in Section 6 of Loeffen (2008), let a be the greatest minimizer of the derivative of the q-scale function, taking its right-hand limit at zero. The maximum minimizer exists. When the Gaussian coefficient is 7/5, a lies between 3/10 and 1/2 and the derivative fails to be nondecreasing after a. When the coefficient is 2, a lies between 10 and 11 and the derivative is nondecreasing after a.
-- source:
--   R. L. Loeffen, On optimality of the barrier strategy in de Finetti’s dividend problem for spectrally negative Lévy processes, Annals of Applied Probability 18 (2008), Section 6, Figures 1–2, doi:10.1214/07-AAP504. Builds on WillR’s Prove2Me statement and the accepted queelius scale-function formula 8da1faf1-f6ab-5114-99a3-19ebcf318dd0. Proof and rational bounds prepared with OpenAI Codex under Alexander Richard Towell’s direction.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Full.erlang_barrier_locations
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hdiscount : q = 1/10) (s : ℝ) (hs : X.σ = s)
    (hcases : s = 7/5 ∨ s = 2)
    (hψ : ∀ u : ℝ, 0 ≤ u →
      X.ψ u = (107/5)*u-10+10/(1+u)^2+s^2*u^2/2) :
    let S : Set ℝ := {a | 0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x → scaleDeriv W a ≤ scaleDeriv W x}
    let a := sSup S
    IsGreatest S a ∧
    (s = 7/5 → a ∈ Ioo (3/10 : ℝ) (1/2) ∧
      ¬ MonotoneOn (scaleDeriv W) (Ici a)) ∧
    (s = 2 → a ∈ Ioo (10 : ℝ) 11 ∧ MonotoneOn (scaleDeriv W) (Ici a)) := by sorry
