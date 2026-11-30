-- Prove2me | Theorems.hex_cd.hex_61.Thm_Auto_aux_sandwich_prismForm_finset_sum
-- name    : Auto.aux_sandwich_prismForm_finset_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:01:55.742325+00:00
-- url     : https://prove2.me/theorems/cd6183e3-b0e0-5b24-bee2-6bd7a7dd9c49
-- title:
--   Auto: aux sandwich prism Form finset sum
-- statement:
--   The Auto construction uses the aux sandwich prism Form finset sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L314-L358
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L314-L358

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

theorem Auto.aux_sandwich_prismForm_finset_sum {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {α : Type*} (s : Finset α) (M : α → MKernel k)
    (hM : ∀ a ∈ s, MemW0 (M a))
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    prismForm n k hk hkn (fun y => ∑ a ∈ s, M a y) (fun i => F i) =
      ∑ a ∈ s, prismForm n k hk hkn (M a) (fun i => F i) := by sorry
