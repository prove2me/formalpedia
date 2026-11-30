-- Prove2me | Theorems.hex_53.hex_6f.Thm_Auto_aux_C_diagonalSquareRoot_two_nonneg
-- name    : Auto.aux_C_diagonalSquareRoot_two_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:41:31.114584+00:00
-- url     : https://prove2.me/theorems/536f79f6-305d-598b-ae22-a86329bc717d
-- title:
--   Auto: aux C diagonal Square Root two nonneg
-- statement:
--   This auxiliary sign check permits the diagonal-square-root bound to be enlarged by the
--   scale-comparison factor in the kernel estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1136-L1142
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1136-L1142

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

theorem Auto.aux_C_diagonalSquareRoot_two_nonneg :
    0 ≤ C_diagonalSquareRoot 2 := by sorry
