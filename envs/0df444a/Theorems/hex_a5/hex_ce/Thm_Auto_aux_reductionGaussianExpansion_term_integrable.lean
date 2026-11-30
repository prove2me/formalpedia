-- Prove2me | Theorems.hex_a5.hex_ce.Thm_Auto_aux_reductionGaussianExpansion_term_integrable
-- name    : Auto.aux_reductionGaussianExpansion_term_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:51:12.926129+00:00
-- url     : https://prove2.me/theorems/a5ce26eb-b3e9-5719-8961-0eda94f06a1f
-- title:
--   Auto: aux reduction Gaussian Expansion term integrable
-- statement:
--   Each weighted dyadic two-dimensional Gaussian term is integrable.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5429-L5439
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5429-L5439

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

theorem Auto.aux_reductionGaussianExpansion_term_integrable
    (p : SequencePair) (hp : ∀ r : Fin 2, SpacedSequence (p r))
    (u : Fin 2) (j : ℤ) (m : Fin 2 → ℕ) :
    Integrable (fun v : RealPlane => gaussianExpansionWeight m *
      twoDimensionalGaussian (fun r => gaussianExpansionPair p m r j) u v) := by sorry
