-- Prove2me | Theorems.hex_c6.hex_0e.Thm_RefractedLevy2010_Bridges_rawCompoundStrongApproximation
-- name    : RefractedLevy2010.Bridges.rawCompoundStrongApproximation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:31:33.565535+00:00
-- url     : https://prove2.me/theorems/c60e8cdf-f42e-5dd0-a608-54544965dc52
-- title:
--   Genuine common-law strong approximation by bounded-variation negative compound paths
-- statement:
--   Genuine common-law strong approximation by bounded-variation negative compound paths.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_75.hex_45.Def_LeanLevy_RandomMeasure_TimeSpacePoisson

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 950000

theorem RefractedLevy2010.Bridges.rawCompoundStrongApproximation {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : 0<δ) (hUBV : ¬ X.BoundedVariation) :
    ∃ (Ω' : Type) (m' : MeasurableSpace Ω') (Q : Measure Ω')
      (𝒢 : Filtration ℝ≥0 m') (𝒢n : ℕ → Filtration ℝ≥0 m')
      (Y : SpectrallyNegativeLevy Q 𝒢) (Yn : ∀ n,SpectrallyNegativeLevy Q (𝒢n n)),
      ¬ Y.BoundedVariation ∧ X.ψ=Y.ψ ∧
      IdentDistrib (fun ω t => X.X t ω) (fun ω t => Y.X t ω) P Q ∧ StrongApprox Y Yn δ  := by sorry
