-- Prove2me | Theorems.hex_b8.hex_7c.Thm_Auto_constantMainAuxiliaryTwo
-- name    : Auto.constantMainAuxiliaryTwo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:30:49.346416+00:00
-- url     : https://prove2.me/theorems/b87ce29e-b6ce-5728-a312-c4ab20f033f6
-- title:
--   Auto: constant Main Auxiliary Two
-- statement:
--   **Lemma (constant $C_{\text{lem:main\_aux2}}$).**
--
--   $$
--   C_{\text{lem:main\_aux2}}<2^{578}.
--   $$
--
--   See also `Auto.mainAuxTwo`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3916-L3935
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3916-L3935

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

theorem Auto.constantMainAuxiliaryTwo {n : ℕ} (hn : 2 ≤ n) :
    C_mainAuxTwo n < (2 : ℝ) ^ 578 := by sorry
