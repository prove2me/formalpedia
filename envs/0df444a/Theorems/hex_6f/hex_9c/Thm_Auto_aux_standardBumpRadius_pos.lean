-- Prove2me | Theorems.hex_6f.hex_9c.Thm_Auto_aux_standardBumpRadius_pos
-- name    : Auto.aux_standardBumpRadius_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:28:58.44441+00:00
-- url     : https://prove2.me/theorems/6f9c8cf8-943d-579e-823c-824ed7fc6cd5
-- title:
--   Auto: aux standard Bump Radius pos
-- statement:
--   For `Auto.standardBumpProperties`, the short interval radii
--    are positive.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L694-L695
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L694-L695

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

theorem Auto.aux_standardBumpRadius_pos (i : ℕ) : 0 < aux_standardBumpRadius i := by sorry
