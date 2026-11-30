-- Prove2me | Theorems.hex_8f.hex_83.Thm_Complex_mvBetaIntegralOne_eq_mvBeta
-- name    : Complex.mvBetaIntegralOne_eq_mvBeta
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:11:12.820865+00:00
-- url     : https://prove2.me/theorems/8f83c94b-b7bd-4380-9fd6-7e3c6dea318a
-- title:
--   Complex: mv Beta Integral One eq mv Beta
-- statement:
--   DLMF 5.14.1: the solid-simplex integral without a slack-coordinate factor equals the
--   multivariate Beta function with slack parameter one.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Beta/Complex/Integral.lean#L464-L467
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Beta/Complex/Integral.lean#L464-L467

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

theorem Complex.mvBetaIntegralOne_eq_mvBeta {n : ℕ} {b : Fin n → ℂ} (hb : ∀ i, 0 < (b i).re) :
    mvBetaIntegralOne b = mvBeta (Fin.cons 1 b) := by sorry
