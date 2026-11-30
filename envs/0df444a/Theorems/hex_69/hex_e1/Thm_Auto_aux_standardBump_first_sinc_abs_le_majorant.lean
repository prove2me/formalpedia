-- Prove2me | Theorems.hex_69.hex_e1.Thm_Auto_aux_standardBump_first_sinc_abs_le_majorant
-- name    : Auto.aux_standardBump_first_sinc_abs_le_majorant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:45:07.87341+00:00
-- url     : https://prove2.me/theorems/69e1eeba-4ff4-4a5d-8566-05e51717c88f
-- title:
--   Auto: aux standard Bump first sinc abs le majorant
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   is a global decay bound for the first short-interval sinc factor.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1762-L1770
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1762-L1770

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

theorem Auto.aux_standardBump_first_sinc_abs_le_majorant (x : ℝ) :
    |Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ 0)| ≤
      4 * (1 + |x|)⁻¹ := by sorry
