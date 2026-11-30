-- Prove2me | Theorems.hex_70.hex_4e.Thm_Auto_constantPhiJProposition
-- name    : Auto.constantPhiJProposition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:45:29.703164+00:00
-- url     : https://prove2.me/theorems/704eed41-1100-56c0-9df1-ac58843cfc29
-- title:
--   Auto: constant Phi JProposition
-- statement:
--   **Lemma (constant $C_{\text{lem:Phij\_prop}}$).**
--
--   $$
--   C_{\text{lem:Phij\_prop}}=2^{27}.
--   $$
--
--   See also `Auto.phiJProperties`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2610-L2612
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2610-L2612

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.constantPhiJProposition : C_phiJProperties = (2 : ℝ) ^ 27 := by sorry
