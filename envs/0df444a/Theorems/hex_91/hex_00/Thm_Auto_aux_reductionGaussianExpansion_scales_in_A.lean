-- Prove2me | Theorems.hex_91.hex_00.Thm_Auto_aux_reductionGaussianExpansion_scales_in_A
-- name    : Auto.aux_reductionGaussianExpansion_scales_in_A
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:50:40.724225+00:00
-- url     : https://prove2.me/theorems/91001089-ef45-5718-ae7c-b59706b7bc1a
-- title:
--   Auto: aux reduction Gaussian Expansion scales in A
-- statement:
--   Coordinatewise dyadic dilation preserves the spaced-sequence condition in
--   the Gaussian expansion of `increaseDataBracketDomination`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5143-L5150
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5143-L5150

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

theorem Auto.aux_reductionGaussianExpansion_scales_in_A {n : ℕ}
    (D : ReductionData) (h : ℕ)
    (w : aux_ReductionBracketDominationWitness (n := n) D h)
    (b : ReductionScaleTriple D.a × Fin 8) (hb : b ∈ w.B)
    (m : Fin 2 → ℕ) (r : Fin 2) :
    SpacedSequence (gaussianExpansionPair (w.scales b) m r) := by sorry
