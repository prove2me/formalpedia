-- Prove2me | Theorems.hex_d1.hex_cb.Thm_DirichletTransform_hasDerivAt_positiveGammaPower
-- name    : DirichletTransform.hasDerivAt_positiveGammaPower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:06:05.008616+00:00
-- url     : https://prove2.me/theorems/d1cb5c72-642e-5051-a602-3751e0443a05
-- title:
--   Dirichlet Transform: has Deriv At positive Gamma Power
-- statement:
--   The Dirichlet Transform construction uses the has Deriv At positive Gamma Power property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/PositiveCpow.lean#L85-L95
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/PositiveCpow.lean#L85-L95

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

theorem DirichletTransform.hasDerivAt_positiveGammaPower {a : ℂ} (ha : 2 < a.re) (x : ℝ) :
    HasDerivAt (positiveGammaPower a) (positiveGammaPower (a - 1) x) x := by sorry
