-- Prove2me | Theorems.hex_6c.hex_7a.Thm_Auto_aux_reductionBracketScales_distance
-- name    : Auto.aux_reductionBracketScales_distance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:31:25.107311+00:00
-- url     : https://prove2.me/theorems/6c7a6541-38b8-5eef-94b5-697eef54382c
-- title:
--   Auto: aux reduction Bracket Scales distance
-- statement:
--   Every tagged bracket scale stays within the distance budget required by
--   the reduction witness.  The maximum cases use the common-distance maximum
--   lemma, so the `h = 0` and positive-height slot tables are handled uniformly.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2978-L3081
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2978-L3081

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

theorem Auto.aux_reductionBracketScales_distance (D : ReductionData) (h : ℕ)
    (b : ReductionScaleTriple D.a × Fin 8) :
    ∀ r : Fin 2,
      SequenceDistance D.a (aux_reductionBracketScales D h b r) ≤
        ((1 + h : ℕ) : WithTop ℕ) := by sorry
