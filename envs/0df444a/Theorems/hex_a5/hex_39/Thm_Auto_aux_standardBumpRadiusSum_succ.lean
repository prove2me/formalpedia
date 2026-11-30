-- Prove2me | Theorems.hex_a5.hex_39.Thm_Auto_aux_standardBumpRadiusSum_succ
-- name    : Auto.aux_standardBumpRadiusSum_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:08:36.108922+00:00
-- url     : https://prove2.me/theorems/a539d93b-0dfd-586b-af71-0dd1d99635a4
-- title:
--   Auto: aux standard Bump Radius Sum succ
-- statement:
--   For `Auto.standardBumpProperties`, this is the recursive
--    decomposition of the radius sum.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L715-L718
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L715-L718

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

theorem Auto.aux_standardBumpRadiusSum_succ (n : ℕ) :
    aux_standardBumpRadiusSum (n + 1) =
      aux_standardBumpRadiusSum n + aux_standardBumpRadius n := by sorry
