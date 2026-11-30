-- Prove2me | Theorems.hex_94.hex_c7.Thm_Auto_aux_reductionGaussianTerm_memW0
-- name    : Auto.aux_reductionGaussianTerm_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:32:22.205149+00:00
-- url     : https://prove2.me/theorems/94c7c0a5-770e-5b3d-8383-0b02a55d91bc
-- title:
--   Auto: aux reduction Gaussian Term mem W0
-- statement:
--   Each enumerated Gaussian-majorant term belongs to the Wiener space.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6180-L6193
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6180-L6193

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

theorem Auto.aux_reductionGaussianTerm_memW0 {n : ℕ} (D : ReductionData) (h : ℕ)
    (w : aux_ReductionGaussianExpansionWitness (n := n) D h)
    (N : ℕ) (j : ℤ) : MemW0 (aux_reductionGaussianTerm D h w N j) := by sorry
