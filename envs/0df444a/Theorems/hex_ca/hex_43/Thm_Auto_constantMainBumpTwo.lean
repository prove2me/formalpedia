-- Prove2me | Theorems.hex_ca.hex_43.Thm_Auto_constantMainBumpTwo
-- name    : Auto.constantMainBumpTwo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:07:56.70184+00:00
-- url     : https://prove2.me/theorems/ca434d53-1e16-4a4e-9e03-e3a7d904ce15
-- title:
--   Auto: constant Main Bump Two
-- statement:
--   **Lemma (constant $C_{\text{lem:mainbump2}}$).**
--
--   $$
--   C_{\text{lem:mainbump2}}<\tfrac{27}{32}2^{658}<2^{658}.
--   $$
--
--   See also `Auto.mainBumpTwo`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L4418-L4459
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L4418-L4459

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

theorem Auto.constantMainBumpTwo {n : ℕ} (hn : 2 ≤ n) :
    C_mainBumpTwo n < (27 / 32 : ℝ) * (2 : ℝ) ^ 658 := by sorry
