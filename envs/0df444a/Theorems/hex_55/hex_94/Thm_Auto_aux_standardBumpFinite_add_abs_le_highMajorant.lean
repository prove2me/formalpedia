-- Prove2me | Theorems.hex_55.hex_94.Thm_Auto_aux_standardBumpFinite_add_abs_le_highMajorant
-- name    : Auto.aux_standardBumpFinite_add_abs_le_highMajorant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:45:18.053253+00:00
-- url     : https://prove2.me/theorems/5594ad45-ec9e-4f40-aa2e-ae4de9249169
-- title:
--   Auto: aux standard Bump Finite add abs le high Majorant
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   is the arbitrary-order finite-product majorant from which the weighted bounds are passed to the
--   limit.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1970-L2004
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1970-L2004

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

theorem Auto.aux_standardBumpFinite_add_abs_le_highMajorant (r l : ℕ) (x : ℝ) :
    |standardBumpFinite (r + l) x| ≤
      3 * (2 : ℝ) ^ (r * (r - 1) / 2 + 2 * r) * (1 + |x|)⁻¹ ^ (r + 1) := by sorry
