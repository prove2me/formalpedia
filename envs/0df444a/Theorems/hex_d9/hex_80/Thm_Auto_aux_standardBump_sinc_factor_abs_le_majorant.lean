-- Prove2me | Theorems.hex_d9.hex_80.Thm_Auto_aux_standardBump_sinc_factor_abs_le_majorant
-- name    : Auto.aux_standardBump_sinc_factor_abs_le_majorant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:38:07.394006+00:00
-- url     : https://prove2.me/theorems/d980c5dd-a5fe-420b-8049-0ea74977e072
-- title:
--   Auto: aux standard Bump sinc factor abs le majorant
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   gives the global one-factor decay estimate used to obtain arbitrary polynomial moments of the
--   standard bump.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1897-L1918
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1897-L1918

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_standardBump_sinc_factor_abs_le_majorant (i : ℕ) (x : ℝ) :
    |Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i)| ≤
      (2 : ℝ) ^ (i + 2) * (1 + |x|)⁻¹ := by sorry
