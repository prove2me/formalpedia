-- Prove2me | Theorems.hex_75.hex_0d.Thm_Auto_aux_double_telescope
-- name    : Auto.aux_double_telescope
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:16:20.736143+00:00
-- url     : https://prove2.me/theorems/750d1645-6e72-5036-8995-013b80aab070
-- title:
--   Auto: aux double telescope
-- statement:
--   The scale sum of sandwich terms telescopes to its two endpoint products.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L1281-L1287
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L1281-L1287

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

theorem Auto.aux_double_telescope {n : ℕ} (γ : GeometricParameters n) (J : ℕ)
    (y : RealVector γ.k × RealVector γ.k) :
    (∑ j ∈ Finset.range J,
      (∑ i, sandwichKernel γ (gaussianDifference γ) i (j : ℤ) y)) =
      aux_gammaBoundaryProduct γ (-1) y - aux_gammaBoundaryProduct γ ((J : ℤ) - 1) y := by sorry
