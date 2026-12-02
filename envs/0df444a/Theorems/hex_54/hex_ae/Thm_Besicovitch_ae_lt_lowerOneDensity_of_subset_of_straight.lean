-- Prove2me | Theorems.hex_54.hex_ae.Thm_Besicovitch_ae_lt_lowerOneDensity_of_subset_of_straight
-- name    : Besicovitch.ae_lt_lowerOneDensity_of_subset_of_straight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:10:35.372797+00:00
-- url     : https://prove2.me/theorems/54ae2e11-80a7-50b5-8d96-da6907b345be
-- title:
--   Besicovitch: ae lt lower One Density of subset of straight
-- statement:
--   A straight measurable subset inherits every strictly smaller lower-density threshold almost
--   everywhere from a finite measurable ambient set.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/DensityLocalization.lean#L62-L163
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/DensityLocalization.lean#L62-L163

module
public import Definitions.hex_85.hex_22.Def_Besicovitch_Rectifiability_DensityPoint
public import Definitions.hex_f0.hex_19.Def_Besicovitch_Rectifiability_Straight
public import Definitions.hex_14.hex_41.Def_Besicovitch_Measure_DensityBasic
public import Definitions.hex_d1.hex_a1.Def_Besicovitch_Measure_DensityLocalization
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {E : Type*} [MetricSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

theorem Besicovitch.ae_lt_lowerOneDensity_of_subset_of_straight
    {e a : Set E} (ha : MeasurableSet a) (hae : a ⊆ e)
    (he_fin : μH[1] e < ∞) (ha_straight : IsStraightMeasure (μH[1].restrict a))
    {beta gamma : ℝ} (hbeta : 0 ≤ beta) (hbeta_gamma : beta < gamma)
    (hdensity : ∀ᵐ x ∂μH[1].restrict a,
      ENNReal.ofReal gamma ≤ lowerOneDensity e x) :
    ∀ᵐ x ∂μH[1].restrict a,
      ENNReal.ofReal beta < lowerOneDensity a x := by sorry
