-- Prove2me | Theorems.hex_58.hex_8f.Thm_Mata2024_Bridges_upperPotentialAffine
-- name    : Mata2024.Bridges.upperPotentialAffine
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T15:16:29.964367+00:00
-- url     : https://prove2.me/theorems/588fdaa4-aa92-5706-a079-ca0c5542ae62
-- title:
--   Affine linearity of the killed upper-reflection potential
-- statement:
--   The expected discounted occupation of an affine combination is the same affine combination of the discounted occupations, using the measurable upper-reflection path.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_b6.hex_1a.Thm_Noba2021_Bridges_drawdownRegularVersion
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Theorems.hex_51.hex_72.Thm_Noba2021_Bridges_strictPositivePassageMeasurable
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.upperPotentialAffine {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (θ b A r C : ℝ) (hθ : 0 < θ) (hb : 0 ≤ b) (f : ℝ → ℝ) (hf : Measurable f)
    (hF : ∀ x, |f x| ≤ C) :
    Hres M θ b (fun y => A-r*f y) b =
      A*Hres M θ b (fun _ => 1) b - r*Hres M θ b f b := by sorry
