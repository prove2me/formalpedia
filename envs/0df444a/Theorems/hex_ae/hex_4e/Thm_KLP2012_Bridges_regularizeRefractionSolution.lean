-- Prove2me | Theorems.hex_ae.hex_4e.Thm_KLP2012_Bridges_regularizeRefractionSolution
-- name    : KLP2012.Bridges.regularizeRefractionSolution
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:31:23.38755+00:00
-- url     : https://prove2.me/theorems/ae4eabdc-2369-5e7f-afa0-9b47c0b66fa3
-- title:
--   Completeness repairs exceptional refraction trajectories without changing the almost-sure process
-- statement:
--   Completeness repairs exceptional refraction trajectories without changing the almost-sure process.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory Set Filter ProbabilityTheory AvramDividend.Classical KLP2012
open scoped NNReal ENNReal Topology
noncomputable section

theorem KLP2012.Bridges.regularizeRefractionSolution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω,P A=0 → MeasurableSet[𝓕 0] A)
    (δ b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : RefractionSolution X δ b x U) :
    ∃ V : ℝ≥0 → Ω → ℝ, RefractedLevy2010.IsSolution X δ b x V ∧
      (∀ᵐ ω ∂P,∀ t : ℝ≥0,V t ω=U t ω)  := by sorry
