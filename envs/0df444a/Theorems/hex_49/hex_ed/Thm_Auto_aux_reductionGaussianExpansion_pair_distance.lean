-- Prove2me | Theorems.hex_49.hex_ed.Thm_Auto_aux_reductionGaussianExpansion_pair_distance
-- name    : Auto.aux_reductionGaussianExpansion_pair_distance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:51:21.737136+00:00
-- url     : https://prove2.me/theorems/49ed4830-f81e-46ee-85bf-8ff1c821e4db
-- title:
--   Auto: aux reduction Gaussian Expansion pair distance
-- statement:
--   The dyadic Gaussian expansion adds at most the total dyadic exponent to
--   the pair-distance budget from `increaseDataBracketDomination`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5156-L5197
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5156-L5197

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

theorem Auto.aux_reductionGaussianExpansion_pair_distance {n : ℕ}
    (D : ReductionData) (h : ℕ)
    (w : aux_ReductionBracketDominationWitness (n := n) D h)
    (b : ReductionScaleTriple D.a × Fin 8) (hb : b ∈ w.B)
    (m : Fin 2 → ℕ) :
    sequencePairDistance (gaussianExpansionPair (w.scales b) m) ≤
      ((2 * (1 + h) + m 0 + m 1 : ℕ) : WithTop ℕ) := by sorry
