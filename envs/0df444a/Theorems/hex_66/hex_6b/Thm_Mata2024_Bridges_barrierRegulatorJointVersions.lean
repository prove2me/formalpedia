-- Prove2me | Theorems.hex_66.hex_6b.Thm_Mata2024_Bridges_barrierRegulatorJointVersions
-- name    : Mata2024.Bridges.barrierRegulatorJointVersions
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:47:57.204415+00:00
-- url     : https://prove2.me/theorems/666be046-6575-51b0-998c-830e4a8aef4c
-- title:
--   barrierRegulatorJointVersions
-- statement:
--   Choose jointly measurable versions of the driver and canonical barrier regulators.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.barrierRegulatorJointVersions {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (x : ℝ) :
    ∃ V : Ω×ℝ→ℝ, Measurable V ∧ (∀ᵐ ω ∂P, ∀ t,V (ω,t)=x+M.X t.toNNReal ω) ∧
      ∀ a > 0, ∃ L R : Ω×ℝ→ℝ, Measurable L ∧ Measurable R ∧
        ∀ᵐ ω ∂P, ∀ t,L (ω,t)=(barrier M a x).L t.toNNReal ω ∧
          R (ω,t)=(barrier M a x).R t.toNNReal ω := by sorry
