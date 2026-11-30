-- Prove2me | Theorems.hex_9e.hex_5a.Thm_Auto_aux_reductionGaussianTerm_summable
-- name    : Auto.aux_reductionGaussianTerm_summable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:52:05.24813+00:00
-- url     : https://prove2.me/theorems/9e5a9650-f920-578b-b732-46a61e1a3b2d
-- title:
--   Auto: aux reduction Gaussian Term summable
-- statement:
--   The enumerated Gaussian-majorant series is pointwise summable.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6209-L6236
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6209-L6236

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

theorem Auto.aux_reductionGaussianTerm_summable {n : ℕ} (D : ReductionData) (h : ℕ)
    (w : aux_ReductionGaussianExpansionWitness (n := n) D h)
    (j : ℤ) (x : RealVector 1 × RealVector 1) :
    Summable (fun N => aux_reductionGaussianTerm D h w N j x) := by sorry
