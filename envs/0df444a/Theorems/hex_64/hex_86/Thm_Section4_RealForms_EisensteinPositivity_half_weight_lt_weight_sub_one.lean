-- Prove2me | Theorems.hex_64.hex_86.Thm_Section4_RealForms_EisensteinPositivity_half_weight_lt_weight_sub_one
-- name    : Section4.RealForms.EisensteinPositivity.half_weight_lt_weight_sub_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:52:23.438443+00:00
-- url     : https://prove2.me/theorems/6486aa94-03e9-422b-b6cc-52db7e7d373a
-- title:
--   Eisenstein Positivity: half weight lt weight sub one
-- statement:
--   The Eisenstein exponent `k - 1` is strictly larger than the cusp-growth exponent `k / 2`
--   in every admissible weight.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinPositivity.lean#L109-L113
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinPositivity.lean#L109-L113

import Definitions.hex_44.hex_f5.Def_Section4_EisensteinDecomposition
import Mathlib.NumberTheory.ZetaValues
import Definitions.hex_2a.hex_10.Def_Section4_EisensteinPositivity
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinPositivity

theorem Section4.RealForms.EisensteinPositivity.half_weight_lt_weight_sub_one (k : ℕ) (hkpos : 0 < k) (hk4 : k % 4 = 0) :
    (k : ℝ) / 2 < (k : ℝ) - 1 := by sorry
