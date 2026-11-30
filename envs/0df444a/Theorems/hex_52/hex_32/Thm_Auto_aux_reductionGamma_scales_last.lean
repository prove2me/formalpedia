-- Prove2me | Theorems.hex_52.hex_32.Thm_Auto_aux_reductionGamma_scales_last
-- name    : Auto.aux_reductionGamma_scales_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:52:23.082586+00:00
-- url     : https://prove2.me/theorems/5232bf1e-20ff-5e69-8a78-0b3a35e24fba
-- title:
--   Auto: aux reduction Gamma scales last
-- statement:
--   The terminal scale pair is the equal pair producing `reductionSigma`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6360-L6369
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6360-L6369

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

theorem Auto.aux_reductionGamma_scales_last {n : ℕ} (hn : 2 ≤ n) (D : ReductionData)
    (h : ℕ) (w : aux_ReductionGaussianExpansionWitness (n := n) D h)
    (b : ReductionScaleTriple D.a × Fin 8) (hb : b ∈ w.bracket.B) (m : Fin 2 → ℕ) :
    (aux_reductionGamma hn D h w b hb m).scales (Fin.last 1) =
      aux_reductionSigmaScalePair D h := by sorry
