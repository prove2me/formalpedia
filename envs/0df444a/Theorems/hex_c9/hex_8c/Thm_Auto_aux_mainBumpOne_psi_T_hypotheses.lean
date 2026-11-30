-- Prove2me | Theorems.hex_c9.hex_8c.Thm_Auto_aux_mainBumpOne_psi_T_hypotheses
-- name    : Auto.aux_mainBumpOne_psi_T_hypotheses
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:06:21.509906+00:00
-- url     : https://prove2.me/theorems/c98c37f2-4c09-4420-bcee-dccbeea61698
-- title:
--   Auto: aux main Bump One psi T hypotheses
-- statement:
--   The Auto construction uses the aux main Bump One psi T hypotheses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3371-L3418
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3371-L3418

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

theorem Auto.aux_mainBumpOne_psi_T_hypotheses (phi : SchwartzMap ℝ ℝ)
    (hwin : cnWindow C_uniPair N_uniPair phi) :
    aux_mainAuxiliaryFourierHypotheses
      (Auto.aux_sd_T
        (fun x ↦ aux_mainBumpOne_psi phi x)) := by sorry
