-- Prove2me | Theorems.hex_77.hex_dc.Thm_Auto_constantMainBumpOneLongOne
-- name    : Auto.constantMainBumpOneLongOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:26:38.203806+00:00
-- url     : https://prove2.me/theorems/77dcd47c-b617-546f-9d83-3d2727668482
-- title:
--   Auto: constant Main Bump One Long One
-- statement:
--   **Lemma (constant $C_{\text{lem:mainbump1\_long1}}$).**
--
--   $$
--   C_{\text{lem:mainbump1\_long1}}<2^{605}.
--   $$
--
--   See also `Auto.mainBumpOneLongOne`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L2339-L2351
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L2339-L2351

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

theorem Auto.constantMainBumpOneLongOne {n : ℕ} (hn : 2 ≤ n) :
    C_mainBumpOneLongOne n < (2 : ℝ) ^ 605 := by sorry
