-- Prove2me | Theorems.hex_c5.hex_b6.Thm_DirichletTransform_norm_invGamma_add_nat_le
-- name    : DirichletTransform.norm_invGamma_add_nat_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:27.601348+00:00
-- url     : https://prove2.me/theorems/c5b6bb92-ce91-4af2-8b95-21e3316d25ae
-- title:
--   Dirichlet Transform: norm inv Gamma add nat le
-- statement:
--   Reciprocal Gamma gains at least factorial decay under positive integer shifts
--   in the half-plane `1 ≤ re s`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Gamma.lean#L132-L149
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Gamma.lean#L132-L149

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

theorem DirichletTransform.norm_invGamma_add_nat_le {s : ℂ} (hs : 1 ≤ s.re) (n : ℕ) :
    ‖(Gamma (s + n))⁻¹‖ ≤ ‖(Gamma s)⁻¹‖ / (n.factorial : ℝ) := by sorry
