-- Prove2me | Theorems.hex_89.hex_2c.Thm_AnalyticOnNhd_conjWirtingerDeriv_eq_zero
-- name    : AnalyticOnNhd.conjWirtingerDeriv_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:06:19.044802+00:00
-- url     : https://prove2.me/theorems/892c1e81-52d6-516c-ae10-9372cc2cdc2c
-- title:
--   Analytic On Nhd: conj Wirtinger Deriv eq zero
-- statement:
--   The antiholomorphic Wirtinger derivative vanishes for a holomorphic function.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyRiemann.lean#L91-L95
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyRiemann.lean#L91-L95

module
public import Mathlib.Analysis.Complex.Conformal
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_56.hex_12.Def_SeveralComplexVariables_CauchyRiemann
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function Set
open scoped Classical Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [CompleteSpace F]

theorem AnalyticOnNhd.conjWirtingerDeriv_eq_zero {U : Set (ι → ℂ)}
    {f : (ι → ℂ) → F} (hf : AnalyticOnNhd ℂ f U) (hU : IsOpen U)
    {z : ι → ℂ} (hz : z ∈ U) (i : ι) : conjWirtingerDeriv i f z = 0 := by sorry
