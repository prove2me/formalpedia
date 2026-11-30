-- Prove2me | Theorems.hex_d6.hex_d1.Thm_Auto_aux_reductionBracketScales_spaced
-- name    : Auto.aux_reductionBracketScales_spaced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:31:16.490533+00:00
-- url     : https://prove2.me/theorems/d6d11c8f-cba3-5c07-8360-d6f7dd4d560c
-- title:
--   Auto: aux reduction Bracket Scales spaced
-- statement:
--   Every scale occurring in one of the labeled bracket slots is a spaced
--   sequence.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2929-L2971
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2929-L2971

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

theorem Auto.aux_reductionBracketScales_spaced (D : ReductionData) (h : ℕ)
    (b : ReductionScaleTriple D.a × Fin 8) :
    ∀ r : Fin 2, SpacedSequence (aux_reductionBracketScales D h b r) := by sorry
