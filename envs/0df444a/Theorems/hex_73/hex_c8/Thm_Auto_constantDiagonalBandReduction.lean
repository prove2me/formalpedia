-- Prove2me | Theorems.hex_73.hex_c8.Thm_Auto_constantDiagonalBandReduction
-- name    : Auto.constantDiagonalBandReduction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:35:37.787056+00:00
-- url     : https://prove2.me/theorems/73c8e0ab-0d3b-4fc1-948c-110da031103c
-- title:
--   Auto: constant Diagonal Band Reduction
-- statement:
--   **Lemma (constant $C_{\text{diagonal band - reduction variant}}$).**
--
--   $$
--   C_{\text{diagonal band - reduction variant}}
--   <\tfrac{63}{64}2^{480}<2^{480}.
--   $$
--
--   See also `Auto.diagonalBandReduction`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1016-L1071
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1016-L1071

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
set_option exponentiation.threshold 600

theorem Auto.constantDiagonalBandReduction :
    C_diagonalBandReduction < (63 / 64 : ℝ) * (2 : ℝ) ^ 480 := by sorry
