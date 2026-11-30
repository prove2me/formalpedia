-- Prove2me | Theorems.hex_99.hex_ad.Thm_DirichletTransform_continuous_positiveCpow
-- name    : DirichletTransform.continuous_positiveCpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:06:00.566686+00:00
-- url     : https://prove2.me/theorems/99ad58a6-7904-5341-9e8f-1587143fc32a
-- title:
--   Dirichlet Transform: continuous positive Cpow
-- statement:
--   The Dirichlet Transform construction uses the continuous positive Cpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/PositiveCpow.lean#L32-L41
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/PositiveCpow.lean#L32-L41

module
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_94.hex_a5.Def_Pochhammer_ComplexPowMeasurable
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Definitions.hex_a8.hex_39.Def_Pochhammer_PositiveCpow
set_option autoImplicit true
@[expose] public section
open Complex Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform

theorem DirichletTransform.continuous_positiveCpow {a : ℂ} (ha : 0 < a.re) :
    Continuous (positiveCpow a) := by sorry
