-- Prove2me | Theorems.hex_d1.hex_d7.Thm_Auto_aux_int_telescope
-- name    : Auto.aux_int_telescope
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:02:28.350693+00:00
-- url     : https://prove2.me/theorems/d1d75e61-d336-5980-b98e-9bf4371501a7
-- title:
--   Auto: aux int telescope
-- statement:
--   The finite telescope in the integer scale parameter.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L543-L551
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L543-L551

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

theorem Auto.aux_int_telescope (f : ℤ → ℝ) (J : ℕ) :
    (∑ j ∈ Finset.range J, (f ((j : ℤ) - 1) - f (j : ℤ))) =
      f (-1) - f ((J : ℤ) - 1) := by sorry
