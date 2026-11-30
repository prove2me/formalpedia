-- Prove2me | Theorems.hex_7a.hex_84.Thm_Auto_aux_kernelBracketProduct_nonneg
-- name    : Auto.aux_kernelBracketProduct_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:52:11.495912+00:00
-- url     : https://prove2.me/theorems/7a8476dd-c3b1-507a-803b-437279562975
-- title:
--   Auto: aux kernel Bracket Product nonneg
-- statement:
--   This auxiliary positivity fact allows finite multiset sums of kernel bracket products to
--   serve as nonnegative majorants.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1164-L1170
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1164-L1170

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section

theorem Auto.aux_kernelBracketProduct_nonneg (q : SequencePair × Fin 2)
    (hq : ∀ r : Fin 2, SpacedSequence (q.1 r)) (j : ℤ) (v : RealPlane) :
    0 ≤ aux_kernelBracketProduct q j v := by sorry
