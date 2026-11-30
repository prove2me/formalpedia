-- Prove2me | Theorems.hex_52.hex_4c.Thm_Complex_measurableSet_mvBetaSimplex
-- name    : Complex.measurableSet_mvBetaSimplex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:04:37.140868+00:00
-- url     : https://prove2.me/theorems/524cbf16-4af3-4887-9f36-5a2650544ea6
-- title:
--   Complex: measurable Set mv Beta Simplex
-- statement:
--   The solid standard simplex is a measurable set.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Beta/Complex/Integral.lean#L40-L46
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Beta/Complex/Integral.lean#L40-L46

module
public import Definitions.hex_46.hex_29.Def_Dirichlet_Beta_Complex_Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Pi
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
public import Definitions.hex_94.hex_a5.Def_Pochhammer_ComplexPowMeasurable
public import Definitions.hex_1c.hex_36.Def_StdSimplexMeasure_FiniteDimensionalHyperplane
public import Definitions.hex_84.hex_e4.Def_StdSimplexMeasure_PiSnoc
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
public import Definitions.hex_47.hex_64.Def_Dirichlet_Beta_Complex_Integral
set_option autoImplicit true
@[expose] public section
open Fintype
public section
noncomputable section
open Complex
variable {ι : Type*} [Fintype ι]
open MeasureTheory MeasurableEquiv

theorem Complex.measurableSet_mvBetaSimplex (n : ℕ) : MeasurableSet (mvBetaSimplex n) := by sorry
