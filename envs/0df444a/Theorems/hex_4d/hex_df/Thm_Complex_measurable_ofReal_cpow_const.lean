-- Prove2me | Theorems.hex_4d.hex_df.Thm_Complex_measurable_ofReal_cpow_const
-- name    : Complex.measurable_ofReal_cpow_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:04:02.251924+00:00
-- url     : https://prove2.me/theorems/4ddfa259-9d2a-5d02-b96e-d99cf9e0d785
-- title:
--   Complex: measurable of Real cpow const
-- statement:
--   Raising a real number, regarded as a complex number, to a fixed complex power is measurable.
--   The possible discontinuity at zero does not affect measurability.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/ComplexPowMeasurable.lean#L26-L29
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/ComplexPowMeasurable.lean#L26-L29

module
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Definitions.hex_94.hex_a5.Def_Pochhammer_ComplexPowMeasurable
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex

theorem Complex.measurable_ofReal_cpow_const (c : ℂ) :
    Measurable fun x : ℝ => (x : ℂ) ^ c := by sorry
