-- Prove2me | Theorems.hex_bc.hex_91.Thm_Auto_constantMainBumpOneLong
-- name    : Auto.constantMainBumpOneLong
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:05:32.847608+00:00
-- url     : https://prove2.me/theorems/bc91ba94-ec1c-59aa-92a8-f6cec1f81e32
-- title:
--   Auto: constant Main Bump One Long
-- statement:
--   **Lemma (constant $C_{\text{lem:mainbump1\_long}}$).**
--
--   $$
--   C_{\text{lem:mainbump1\_long}}<\tfrac{11}{16}2^{606}<2^{606}.
--   $$
--
--   See also `Auto.mainBumpOneLong`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3119-L3149
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3119-L3149

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.constantMainBumpOneLong {n : ℕ} (hn : 2 ≤ n) :
    C_mainBumpOneLong n < (11 / 16 : ℝ) * (2 : ℝ) ^ 606 := by sorry
