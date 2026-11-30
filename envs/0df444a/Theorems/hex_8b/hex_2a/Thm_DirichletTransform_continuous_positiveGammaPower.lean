-- Prove2me | Theorems.hex_8b.hex_2a.Thm_DirichletTransform_continuous_positiveGammaPower
-- name    : DirichletTransform.continuous_positiveGammaPower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:13:41.153137+00:00
-- url     : https://prove2.me/theorems/8b2a51d8-a3ce-5588-b037-6a2346a78028
-- title:
--   Dirichlet Transform: continuous positive Gamma Power
-- statement:
--   The Dirichlet Transform construction uses the continuous positive Gamma Power property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/PositiveCpow.lean#L81-L83
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/PositiveCpow.lean#L81-L83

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

theorem DirichletTransform.continuous_positiveGammaPower {a : ℂ} (ha : 1 < a.re) :
    Continuous (positiveGammaPower a) := by sorry
