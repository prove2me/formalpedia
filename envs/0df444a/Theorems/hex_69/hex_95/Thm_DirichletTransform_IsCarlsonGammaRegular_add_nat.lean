-- Prove2me | Theorems.hex_69.hex_95.Thm_DirichletTransform_IsCarlsonGammaRegular_add_nat
-- name    : DirichletTransform.IsCarlsonGammaRegular.add_nat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:16.668651+00:00
-- url     : https://prove2.me/theorems/6995ad32-e486-543d-80c0-02a9ba897992
-- title:
--   Is Carlson Gamma Regular: add nat
-- statement:
--   Positive integral shifts preserve Gamma regularity.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Gamma.lean#L114-L119
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Gamma.lean#L114-L119

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
set_option autoImplicit true
@[expose] public section
open Finset Polynomial
open Complex
public section
noncomputable section
open DirichletTransform

theorem DirichletTransform.IsCarlsonGammaRegular.add_nat {w : ℂ} (hw : IsCarlsonGammaRegular w) (m : ℕ) :
    IsCarlsonGammaRegular (w + m) := by sorry
