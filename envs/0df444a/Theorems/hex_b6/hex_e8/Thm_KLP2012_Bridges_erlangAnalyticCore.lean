-- Prove2me | Theorems.hex_b6.hex_e8.Thm_KLP2012_Bridges_erlangAnalyticCore
-- name    : KLP2012.Bridges.erlangAnalyticCore
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:33:20.06977+00:00
-- url     : https://prove2.me/theorems/b6e8b474-e275-5fea-be58-cd0ad3580e83
-- title:
--   Exact curvature and zero-threshold slope for the Erlang-2 example
-- statement:
--   Isolate both cubics exactly and recover the true scale functions by Laplace uniqueness. The curvature is positive by a supporting-line inequality; the shifted rate-cap formula yields two decaying slope modes and a strict rational bound.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
open MeasureTheory Set Filter AvramDividend.Classical KLP2012 Kyprianou.Ch08
open scoped NNReal ENNReal Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem KLP2012.Bridges.erlangAnalyticCore {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hc : X.drift = 2067/100) (W V : ℝ → ℝ)
    (hW : IsScaleFunction X (1/10) W)
    (hV : IsScale (fun θ=>X.ψ θ-(2059/100)*θ) (1/10) V)
    (hψ : ∀ θ≥(0:ℝ), X.ψ θ=(2067/100)*θ-10*(1-((1+θ)⁻¹)^2))
    (p₀ φ : ℝ) (hp₀ : IsRoot X.ψ (1/10) p₀)
    (hφ : IsRoot (fun θ=>X.ψ θ-(2059/100)*θ) (1/10) φ) :
    ContDiffOn ℝ 2 W (Ioi 0) ∧ (∀ x>0, 0 < iteratedDeriv 2 W x) ∧
    (1 < deriv (refractionValue V W (1/10) (2059/100) φ 0) (315/100))  := by sorry
