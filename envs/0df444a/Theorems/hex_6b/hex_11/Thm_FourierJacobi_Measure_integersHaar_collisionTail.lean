-- Prove2me | Theorems.hex_6b.hex_11.Thm_FourierJacobi_Measure_integersHaar_collisionTail
-- name    : FourierJacobi.Measure.integersHaar_collisionTail
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T11:43:40.90658+00:00
-- url     : https://prove2.me/theorems/6b11a963-f5b8-53a8-bd43-778daa70d563
-- title:
--   Measure: integers Haar collision Tail
-- statement:
--   The Measure construction uses the integers Haar collision Tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Measure/LocalHaar.lean#L210-L213
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Measure/LocalHaar.lean#L210-L213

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

theorem FourierJacobi.Measure.integersHaar_collisionTail (n : ℕ) :
    integersHaar K (collisionTail K n) = (residueCardinality K : ℝ≥0∞)⁻¹ ^ n := by sorry
