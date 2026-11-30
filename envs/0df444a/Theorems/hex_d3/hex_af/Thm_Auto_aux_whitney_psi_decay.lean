-- Prove2me | Theorems.hex_d3.hex_af.Thm_Auto_aux_whitney_psi_decay
-- name    : Auto.aux_whitney_psi_decay
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:59:49.652536+00:00
-- url     : https://prove2.me/theorems/d3af71fc-f996-589d-ad4a-0d014d26e15c
-- title:
--   Auto: aux whitney psi decay
-- statement:
--   The Auto construction uses the aux whitney psi decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4180-L4225
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4180-L4225

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.aux_whitney_psi_decay
    (psi : SchwartzMap ℝ ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hsupp : Function.support
      (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) ⊆
        aux_annulusOne 1 ((2 : ℝ) ^ 6))
    (hderiv : ∀ m : ℕ, m < 3 → ∀ xi : ℝ,
      ‖iteratedDeriv m
        (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) xi‖ ≤ C)
    (x : ℝ) :
    |psi x| ≤ (2 : ℝ) ^ 9 * C * bracketBump x ^ 2 := by sorry
