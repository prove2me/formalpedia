-- Prove2me | Theorems.hex_b9.hex_e7.Thm_Mata2024_Bridges_barrierExponentialOccupationVersion
-- name    : Mata2024.Bridges.barrierExponentialOccupationVersion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:49:44.598677+00:00
-- url     : https://prove2.me/theorems/b9e748c6-6f5e-5d74-afcf-7660b96ac984
-- title:
--   barrierExponentialOccupationVersion
-- statement:
--   Identify the source discounted barrier occupation with the exponential-product expectation of the same reserve version.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false
noncomputable section

theorem Mata2024.Bridges.barrierExponentialOccupationVersion {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (α a x : ℝ) (hα : 0<α) (ha : 0<a)
    (w : ℝ→ℝ) (hw : ContinuousOn w (Ici 0))
    (V : Ω×ℝ→ℝ) (hmV : Measurable V) (hV : ∀ᵐ ω ∂P, ∀ t,
      V (ω,t)=reserve M x (barrier M a x) t.toNNReal ω) :
    let μ := P.prod (expMeasure α)
    Integrable (fun z => w (V z)) μ ∧
      (∫ z, w (V z) ∂μ) = α*fullOccupation M α x (barrier M a x) w := by sorry
