-- Prove2me | Theorems.hex_d7.hex_be.Thm_Auto_aux_reductionGamma_scales_zero
-- name    : Auto.aux_reductionGamma_scales_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:32:33.394329+00:00
-- url     : https://prove2.me/theorems/d7bee7f4-acaa-583a-bef9-f2a6ba5d90a7
-- title:
--   Auto: aux reduction Gamma scales zero
-- statement:
--   The first scale pair of the geometric data is the Gaussian expansion pair.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6348-L6357
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6348-L6357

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

theorem Auto.aux_reductionGamma_scales_zero {n : ℕ} (hn : 2 ≤ n) (D : ReductionData)
    (h : ℕ) (w : aux_ReductionGaussianExpansionWitness (n := n) D h)
    (b : ReductionScaleTriple D.a × Fin 8) (hb : b ∈ w.bracket.B) (m : Fin 2 → ℕ) :
    (aux_reductionGamma hn D h w b hb m).scales (0 : Fin 2) =
      gaussianExpansionPair (w.bracket.scales b) m := by sorry
