-- Prove2me | Theorems.hex_b4.hex_90.Thm_FourierJacobi_Measure_unitCenteredTail_subset_units
-- name    : FourierJacobi.Measure.unitCenteredTail_subset_units
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T11:42:24.577197+00:00
-- url     : https://prove2.me/theorems/b4902c09-200f-57c6-9cf9-fc36f476b75c
-- title:
--   Measure: unit Centered Tail subset units
-- statement:
--   The Measure construction uses the unit Centered Tail subset units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Measure/LocalHaar.lean#L307-L316
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Measure/LocalHaar.lean#L307-L316

import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.MeasureTheory.Measure.Real
import Definitions.hex_0d.hex_07.Def_FourierJacobi_Measure_NullSets
import Definitions.hex_3a.hex_47.Def_FourierJacobi_Measure_LocalHaar
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel
open scoped ENNReal NNReal
open FourierJacobi FourierJacobi.Measure
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
attribute [local instance] FourierJacobi.Measure.localField_t2Space
variable [MeasurableSpace K] [BorelSpace K]
omit [MeasurableSpace K] [BorelSpace K]

theorem FourierJacobi.Measure.unitCenteredTail_subset_units (a : 𝒪[K]ˣ) {n : ℕ} (hn : 0 < n) :
    unitCenteredTail K a n ⊆ integralUnits K := by sorry
