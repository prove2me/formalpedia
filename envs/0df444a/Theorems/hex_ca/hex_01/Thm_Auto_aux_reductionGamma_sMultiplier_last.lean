-- Prove2me | Theorems.hex_ca.hex_01.Thm_Auto_aux_reductionGamma_sMultiplier_last
-- name    : Auto.aux_reductionGamma_sMultiplier_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:52:24.018122+00:00
-- url     : https://prove2.me/theorems/ca01f579-962e-5c28-aeb1-64d824f82e5d
-- title:
--   Auto: aux reduction Gamma s Multiplier last
-- statement:
--   The terminal multiplier of the geometric data is `reductionSigma`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6372-L6380
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6372-L6380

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

theorem Auto.aux_reductionGamma_sMultiplier_last {n : ℕ} (hn : 2 ≤ n) (D : ReductionData)
    (h : ℕ) (w : aux_ReductionGaussianExpansionWitness (n := n) D h)
    (b : ReductionScaleTriple D.a × Fin 8) (hb : b ∈ w.bracket.B) (m : Fin 2 → ℕ) (j : ℤ) :
    sMultiplier (aux_reductionGamma hn D h w b hb m) (Fin.last 1) j = reductionSigma D h j := by sorry
