-- Prove2me | Theorems.hex_b7.hex_9c.Thm_Auto_aux_sandwichKernel_eq_tensorSquareExtension
-- name    : Auto.aux_sandwichKernel_eq_tensorSquareExtension
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:15:48.276386+00:00
-- url     : https://prove2.me/theorems/b79c705b-ce31-5029-86c1-3e2380541f1c
-- title:
--   Auto: aux sandwich Kernel eq tensor Square Extension
-- statement:
--   The Auto construction uses the aux sandwich Kernel eq tensor Square Extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L1097-L1154
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L1097-L1154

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

theorem Auto.aux_sandwichKernel_eq_tensorSquareExtension {n : ℕ}
    (γ : GeometricParameters n) (X : DoubleSequence γ.k) (i : Fin γ.k)
    (j : ℤ) (f : ℝ → ℝ) (hX : X i j = tensorSquare f) :
    sandwichKernel γ X i j =
      tensorSquareExtension γ.k γ.one_le_k i (aux_positiveTermsOutside γ i j) f := by sorry
