-- Prove2me | Theorems.hex_a4.hex_60.Thm_Auto_aux_prod_filter_gt
-- name    : Auto.aux_prod_filter_gt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:03:01.623912+00:00
-- url     : https://prove2.me/theorems/a46030ce-6a74-51d9-9f41-24d546435cf9
-- title:
--   Auto: aux prod filter gt
-- statement:
--   Reindex a product over the coordinates strictly above a given finite index.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L573-L590
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L573-L590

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

theorem Auto.aux_prod_filter_gt {k : ℕ} (f : Fin k → ℝ) (g : ℕ → ℝ)
    (hg : ∀ m (hm : m < k), g m = f ⟨m, hm⟩) (i : Fin k) :
    (∏ m ∈ Finset.univ.filter (fun m => i < m), f m) =
      ∏ m ∈ Finset.Ico (i.1 + 1) k, g m := by sorry
