-- Prove2me | Theorems.hex_ac.hex_03.Thm_KLP2012_Bridges_zeroThresholdStrictDelayImprovement
-- name    : KLP2012.Bridges.zeroThresholdStrictDelayImprovement
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:24:58.566913+00:00
-- url     : https://prove2.me/theorems/ac03d1c3-982b-55f7-bad9-0ff19567dd9f
-- title:
--   A short delay strictly improves upon immediate maximum-rate dividends in the Erlang example
-- statement:
--   For the exact Erlang-2 parameters, when the zero-threshold payout has derivative greater than one at reserve 3.15, exhibit an admissible strategy that waits for a sufficiently short deterministic time and pays the cap thereafter. The original and delayed policies can be coupled on the same reserve path. At the delay time, the latter reserve is no smaller and therefore its surviving continuation value is no smaller. On the high-probability event that both reserves remain in a neighborhood of the starting reserve, the extra reserve yields more continuation value than the foregone cap dividends; right continuity makes the probability of this event tend to one.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), Erlang example after the main theorem, https://arxiv.org/abs/1008.2363

import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.zeroThresholdStrictDelayImprovement
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (W Wtilde : ℝ → ℝ)
    (hW : IsScaleFunction X (1/10) W)
    (hWt : IsScale (fun θ => X.ψ θ - (2059/100)*θ) (1/10) Wtilde)
    (hBV : X.BoundedVariation) (hc : X.drift = 2067/100)
    (hdensity : LevyDensity X (fun z => 10*z*Real.exp (-z)))
    (hψ : ∀ θ ≥ (0 : ℝ),
      X.ψ θ = (2067/100)*θ - 10*(1-((1+θ)⁻¹)^2))
    (p φ : ℝ)
    (hp : IsRoot X.ψ (1/10) p)
    (hφ : IsRoot (fun θ => X.ψ θ - (2059/100)*θ) (1/10) φ) :
    1 < deriv (refractionValue Wtilde W (1/10) (2059/100) φ 0) (315/100) →
    ∃ l : ℝ≥0 → Ω → ℝ, AdmissibleRate X (315/100) (2059/100) l ∧
      refractionValue Wtilde W (1/10) (2059/100) φ 0 (315/100) <
        strategyValue X (1/10) (315/100) (2059/100) l := by sorry
