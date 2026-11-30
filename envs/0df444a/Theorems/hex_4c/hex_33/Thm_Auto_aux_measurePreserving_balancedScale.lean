-- Prove2me | Theorems.hex_4c.hex_33.Thm_Auto_aux_measurePreserving_balancedScale
-- name    : Auto.aux_measurePreserving_balancedScale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:08:56.007631+00:00
-- url     : https://prove2.me/theorems/4c33977d-146d-52c4-b274-fcd99fe19f41
-- title:
--   Auto: aux measure Preserving balanced Scale
-- statement:
--   The balanced scaling preserves Lebesgue measure.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L682-L700
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L682-L700

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_measurePreserving_balancedScale {a : ℝ} (ha : 0 < a) :
    MeasurePreserving (aux_balancedScale a) volume volume := by sorry
