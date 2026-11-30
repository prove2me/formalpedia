-- Prove2me | Theorems.hex_d0.hex_18.Thm_Auto_aux_formPos_mToK_one
-- name    : Auto.aux_formPos_mToK_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:14:06.486136+00:00
-- url     : https://prove2.me/theorems/d0183a5f-9814-5026-8e0e-4c44461d61c9
-- title:
--   Auto: aux form Pos m To K one
-- statement:
--   The `k = 1` expansion of `mToK` used in `formPos`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L807-L821
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L807-L821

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

theorem Auto.aux_formPos_mToK_one (Psi : MKernel 1) (u : RealVector 1 × ℝ) :
    mToK 1 (by omega) Psi u =
      Psi ((fun _ : Fin 1 => u.1 0 + u.2), fun _ : Fin 1 => u.2) := by sorry
