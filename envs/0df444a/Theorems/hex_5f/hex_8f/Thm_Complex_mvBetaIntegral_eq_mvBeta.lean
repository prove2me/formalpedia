-- Prove2me | Theorems.hex_5f.hex_8f.Thm_Complex_mvBetaIntegral_eq_mvBeta
-- name    : Complex.mvBetaIntegral_eq_mvBeta
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:04:27.228169+00:00
-- url     : https://prove2.me/theorems/5f8f914f-b85f-5334-9f46-602dff9a94b9
-- title:
--   Complex: mv Beta Integral eq mv Beta
-- statement:
--   DLMF 5.14.2: the solid-coordinate Dirichlet integral equals the multivariate Beta function.
--   The slack parameter is placed first in `Fin.cons`; parameter symmetry identifies this convention
--   with the DLMF convention, where it is displayed last.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Beta/Complex/Integral.lean#L457-L460
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Beta/Complex/Integral.lean#L457-L460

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

theorem Complex.mvBetaIntegral_eq_mvBeta {n : ℕ} {b₀ : ℂ} {b : Fin n → ℂ}
    (hb₀ : 0 < b₀.re) (hb : ∀ i, 0 < (b i).re) :
    mvBetaIntegral b₀ b = mvBeta (Fin.cons b₀ b) := by sorry
