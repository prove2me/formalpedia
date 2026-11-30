-- Prove2me | Theorems.hex_93.hex_90.Thm_Auto_aux_standardBump_sinc_prefix_abs_le_majorant
-- name    : Auto.aux_standardBump_sinc_prefix_abs_le_majorant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:45:28.300781+00:00
-- url     : https://prove2.me/theorems/939064df-a451-4099-bdb7-94c0bc92d635
-- title:
--   Auto: aux standard Bump sinc prefix abs le majorant
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   multiplies the one-factor estimates through a finite prefix of the sinc product.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1925-L1948
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1925-L1948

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

theorem Auto.aux_standardBump_sinc_prefix_abs_le_majorant (r : ℕ) (x : ℝ) :
    |∏ i ∈ Finset.range r,
      Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i)| ≤
      (2 : ℝ) ^ (r * (r - 1) / 2 + 2 * r) * (1 + |x|)⁻¹ ^ r := by sorry
