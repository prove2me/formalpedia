-- Prove2me | Theorems.hex_4d.hex_89.Thm_Auto_aux_gaussianDifference_mem
-- name    : Auto.aux_gaussianDifference_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:46:50.070355+00:00
-- url     : https://prove2.me/theorems/4d89cb38-dc9d-53c5-a709-bbb4654afc93
-- title:
--   Auto: aux gaussian Difference mem
-- statement:
--   The Gaussian difference belongs coordinatewise to `W₀`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L758-L762
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L758-L762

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

theorem Auto.aux_gaussianDifference_mem {n : ℕ} (γ : GeometricParameters n) :
    MemDoubleSequence γ.k (gaussianDifference γ) := by sorry
