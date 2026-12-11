-- Prove2me | Theorems.hex_c7.hex_0a.Thm_Mata2024_Bridges_completedObservationRealVersion
-- name    : Mata2024.Bridges.completedObservationRealVersion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:47:52.554777+00:00
-- url     : https://prove2.me/theorems/c70abcec-17b1-5b92-958e-26f1709bb393
-- title:
--   Raw measurable version of a real variable
-- statement:
--   Raw measurable version of a real variable. The statement preserves the exact path and measurability assumptions of the clock reduction.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.completedObservationRealVersion {Ω U : Type} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    (P : Measure Ω) (X : Ω → U) (f : Ω → ℝ)
    (hf : Measurable[(mU.comap X) ⊔ MeasurableSpace.generateFrom
      {S : Set Ω | ∃ N : Set Ω, MeasurableSet[mΩ] N ∧ P N = 0 ∧ S ⊆ N}] f) :
    ∃ g : U → ℝ, Measurable g ∧ f =ᵐ[P] fun ω => g (X ω) := by sorry
