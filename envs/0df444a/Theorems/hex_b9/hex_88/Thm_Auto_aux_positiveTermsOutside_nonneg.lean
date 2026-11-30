-- Prove2me | Theorems.hex_b9.hex_88.Thm_Auto_aux_positiveTermsOutside_nonneg
-- name    : Auto.aux_positiveTermsOutside_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:14:39.955414+00:00
-- url     : https://prove2.me/theorems/b98858c4-9451-4f16-8f88-a3031e2232d4
-- title:
--   Auto: aux positive Terms Outside nonneg
-- statement:
--   The Auto construction uses the aux positive Terms Outside nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L1067-L1073
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L1067-L1073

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

theorem Auto.aux_positiveTermsOutside_nonneg {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (j : ℤ) : ∀ z, 0 ≤ aux_positiveTermsOutside γ i j z := by sorry
