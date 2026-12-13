-- Prove2me | Theorems.hex_c5.hex_0f.Thm_KLP2012_Bridges_completeRefractionDriver
-- name    : KLP2012.Bridges.completeRefractionDriver
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:31:23.282715+00:00
-- url     : https://prove2.me/theorems/c50f036b-d350-51c4-8ede-e5587cf5eaab
-- title:
--   Usual augmentation on the completed measure preserves the Lévy law and its exact driver paths
-- statement:
--   Usual augmentation on the completed measure preserves the Lévy law and its exact driver paths.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical KLP2012
open scoped NNReal ENNReal Topology
noncomputable section

universe u

theorem KLP2012.Bridges.completeRefractionDriver {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) :
    ∃ (Ω' : Type u) (m' : MeasurableSpace Ω') (Q : Measure Ω') (f : Ω' → Ω)
      (G : Filtration ℝ≥0 m') (Y : SpectrallyNegativeLevy Q G),
      MeasurePreserving f Q P ∧ G.IsRightContinuous ∧
      (∀ A : Set Ω',Q A=0 → MeasurableSet[G 0] A) ∧
      (∀ t,MeasurableSpace.comap f (𝓕 t) ≤ G t) ∧
      (∀ t ω,Y.X t ω=X.X t (f ω)) ∧
      Y.ψ=X.ψ ∧ Y.σ=X.σ ∧ Y.ν=X.ν ∧ Y.drift=X.drift  := by sorry
