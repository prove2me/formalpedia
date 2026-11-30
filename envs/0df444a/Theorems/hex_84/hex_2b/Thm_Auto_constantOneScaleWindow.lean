-- Prove2me | Theorems.hex_84.hex_2b.Thm_Auto_constantOneScaleWindow
-- name    : Auto.constantOneScaleWindow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:56:55.634846+00:00
-- url     : https://prove2.me/theorems/842b9ce3-0480-578e-acdb-671eee564fa9
-- title:
--   Auto: constant One Scale Window
-- statement:
--   **Lemma (constant $C_{\text{P:one-scale-estimate-window}}$).**
--
--   $$
--   C_{\text{P:one-scale-estimate-window}}=2^{39}.
--   $$
--
--   See also `Auto.oneScaleEstimateWindow`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1957-L1958
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1957-L1958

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

theorem Auto.constantOneScaleWindow : C_oneScaleEstimateWindow = (2 : ℝ) ^ 39 := by sorry
