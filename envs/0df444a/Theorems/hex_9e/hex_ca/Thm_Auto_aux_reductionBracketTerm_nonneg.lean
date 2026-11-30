-- Prove2me | Theorems.hex_9e.hex_ca.Thm_Auto_aux_reductionBracketTerm_nonneg
-- name    : Auto.aux_reductionBracketTerm_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:21:49.671277+00:00
-- url     : https://prove2.me/theorems/9ecac803-9325-5ef4-8651-c2656de86c20
-- title:
--   Auto: aux reduction Bracket Term nonneg
-- statement:
--   Every labeled bracket product is nonnegative, including the padding
--   slots used to keep the finite carrier uniform.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3145-L3153
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3145-L3153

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

theorem Auto.aux_reductionBracketTerm_nonneg (D : ReductionData) (h : ℕ)
    (b : ReductionScaleTriple D.a × Fin 8) (j : ℤ) (v : RealPlane) :
    0 ≤ aux_reductionBracketTerm D h b j v := by sorry
