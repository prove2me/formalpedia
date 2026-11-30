-- Prove2me | Theorems.hex_c2.hex_4f.Thm_Auto_aux_reductionGaussianExpansion_term_measurable
-- name    : Auto.aux_reductionGaussianExpansion_term_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:51:30.872059+00:00
-- url     : https://prove2.me/theorems/c24fdfae-4a87-40dd-91ed-ba99e85df5fd
-- title:
--   Auto: aux reduction Gaussian Expansion term measurable
-- statement:
--   Each weighted dyadic two-dimensional Gaussian term is measurable.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5417-L5426
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5417-L5426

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

theorem Auto.aux_reductionGaussianExpansion_term_measurable
    (p : SequencePair) (hp : ∀ r : Fin 2, SpacedSequence (p r))
    (u : Fin 2) (j : ℤ) (m : Fin 2 → ℕ) :
    Measurable (fun v : RealPlane => gaussianExpansionWeight m *
      twoDimensionalGaussian (fun r => gaussianExpansionPair p m r j) u v) := by sorry
