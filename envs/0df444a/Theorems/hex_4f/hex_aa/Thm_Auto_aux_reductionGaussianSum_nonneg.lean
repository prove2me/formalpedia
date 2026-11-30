-- Prove2me | Theorems.hex_4f.hex_aa.Thm_Auto_aux_reductionGaussianSum_nonneg
-- name    : Auto.aux_reductionGaussianSum_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:52:01.091333+00:00
-- url     : https://prove2.me/theorems/4faa1bcb-2101-5e04-a21d-0bc9120b3bd7
-- title:
--   Auto: aux reduction Gaussian Sum nonneg
-- statement:
--   Pointwise nonnegativity of the finite Gaussian sum.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6161-L6169
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6161-L6169

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_reductionGaussianSum_nonneg {n : ℕ} (D : ReductionData) (h : ℕ)
    (w : aux_ReductionGaussianExpansionWitness (n := n) D h)
    (m : Fin 2 → ℕ) (j : ℤ) (x : RealVector 1 × RealVector 1) :
    0 ≤ aux_reductionGaussianSum D h w m j x := by sorry
