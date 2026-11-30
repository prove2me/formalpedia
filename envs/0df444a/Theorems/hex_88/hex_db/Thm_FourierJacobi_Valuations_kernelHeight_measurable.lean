-- Prove2me | Theorems.hex_88.hex_db.Thm_FourierJacobi_Valuations_kernelHeight_measurable
-- name    : FourierJacobi.Valuations.kernelHeight_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T13:34:23.965553+00:00
-- url     : https://prove2.me/theorems/88db965c-7e54-4489-a277-f449397393d9
-- title:
--   Valuations: kernel Height measurable
-- statement:
--   The Valuations construction uses the kernel Height measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Valuations/KernelIndices.lean#L239-L240
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Valuations/KernelIndices.lean#L239-L240

import Definitions.hex_91.hex_38.Def_FourierJacobi_Valuations_LocalMatrix
import Definitions.hex_83.hex_44.Def_FourierJacobi_Measure_IntegerShells
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Definitions.hex_47.hex_dc.Def_FourierJacobi_Valuations_KernelIndices
set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Valuations
open FourierJacobi.LocalMatrix
variable {K : Type*} [Field K]
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable [MeasurableSpace K] [BorelSpace K]
attribute [local instance] FourierJacobi.Valuations.kernelField_t2Space
attribute [local instance] FourierJacobi.Valuations.kernelField_secondCountable

theorem FourierJacobi.Valuations.kernelHeight_measurable : Measurable (kernelHeight K) := by sorry
