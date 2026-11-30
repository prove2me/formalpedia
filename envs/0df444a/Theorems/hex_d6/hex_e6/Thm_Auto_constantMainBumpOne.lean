-- Prove2me | Theorems.hex_d6.hex_e6.Thm_Auto_constantMainBumpOne
-- name    : Auto.constantMainBumpOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:06:45.203221+00:00
-- url     : https://prove2.me/theorems/d6e6a72d-e9c9-41aa-8e95-194b12f422f0
-- title:
--   Auto: constant Main Bump One
-- statement:
--   **Lemma (constant $C_{\text{lem:mainbump1}}$).**
--
--   $$
--   C_{\text{lem:mainbump1}}<\tfrac78 2^{610}<2^{610}.
--   $$
--
--   See also `Auto.mainBumpOne`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3689-L3704
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3689-L3704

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

theorem Auto.constantMainBumpOne {n : ℕ} (hn : 2 ≤ n) :
    C_mainBumpOne n < (7 / 8 : ℝ) * (2 : ℝ) ^ 610 := by sorry
