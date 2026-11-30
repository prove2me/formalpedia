-- Prove2me | Theorems.hex_99.hex_73.Thm_Auto_aux_product_telescope
-- name    : Auto.aux_product_telescope
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:03:04.187723+00:00
-- url     : https://prove2.me/theorems/99731ce4-fc35-479f-8b32-98e28d9e1ae6
-- title:
--   Auto: aux product telescope
-- statement:
--   This finite algebraic telescoping identity is used to turn the sum of the
--   Gaussian-difference sandwich terms into its two boundary products.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L502-L540
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L502-L540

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

theorem Auto.aux_product_telescope (a b : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n,
      (∏ j ∈ Finset.range i, b j) * (a i - b i) *
        (∏ j ∈ Finset.Ico (i + 1) n, a j)) =
      (∏ j ∈ Finset.range n, a j) - ∏ j ∈ Finset.range n, b j := by sorry
