-- Prove2me | Theorems.hex_bd.hex_43.Thm_Besicovitch_exists_pure_straight_subset_of_not_rectifiable
-- name    : Besicovitch.exists_pure_straight_subset_of_not_rectifiable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:12:22.168023+00:00
-- url     : https://prove2.me/theorems/bd439186-0c26-5e9d-833e-728e21a12e98
-- title:
--   Besicovitch: exists pure straight subset of not rectifiable
-- statement:
--   A nonrectifiable finite set with density at least `gamma` contains a positive straight,
--   purely unrectifiable subset with density strictly above every `beta < gamma`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/StraightReduction.lean#L33-L70
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/StraightReduction.lean#L33-L70

module
public import Definitions.hex_d1.hex_a1.Def_Besicovitch_Measure_DensityLocalization
public import Definitions.hex_c9.hex_cf.Def_Besicovitch_Rectifiability_Decomposition
public import Definitions.hex_f6.hex_15.Def_Besicovitch_Rectifiability_StraightReduction
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal MeasureTheory
open Besicovitch
variable {E : Type*} [MetricSpace E] [CompleteSpace E] [Nonempty E]
  [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

theorem Besicovitch.exists_pure_straight_subset_of_not_rectifiable
    {e : Set E} (he : MeasurableSet e) (he_fin : μH[1] e < ∞)
    (he_not_rectifiable : ¬IsCountablyOneRectifiable e)
    {beta gamma : ℝ} (hbeta : 0 ≤ beta) (hbeta_gamma : beta < gamma)
    (hdensity : ∀ᵐ x ∂μH[1].restrict e,
      ENNReal.ofReal gamma ≤ lowerOneDensity e x) :
    ∃ a : Set E,
      MeasurableSet a ∧ a ⊆ e ∧ 0 < μH[1] a ∧ μH[1] a < ∞ ∧
        IsPurelyOneUnrectifiable a ∧ IsStraightMeasure (μH[1].restrict a) ∧
          ∀ᵐ x ∂μH[1].restrict a,
            ENNReal.ofReal beta < lowerOneDensity a x := by sorry
