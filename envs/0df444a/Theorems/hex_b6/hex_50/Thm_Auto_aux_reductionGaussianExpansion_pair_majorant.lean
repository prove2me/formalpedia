-- Prove2me | Theorems.hex_b6.hex_50.Thm_Auto_aux_reductionGaussianExpansion_pair_majorant
-- name    : Auto.aux_reductionGaussianExpansion_pair_majorant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:51:13.056878+00:00
-- url     : https://prove2.me/theorems/b6505d7a-e18d-471a-bc73-2c839382a44b
-- title:
--   Auto: aux reduction Gaussian Expansion pair majorant
-- statement:
--   A product of reduction-exponent bracket bumps is dominated by its
--   label-preserving two-coordinate Gaussian expansion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5221-L5344
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5221-L5344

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

theorem Auto.aux_reductionGaussianExpansion_pair_majorant
    (p : SequencePair) (hp : ∀ r : Fin 2, SpacedSequence (p r))
    (u : Fin 2) (j : ℤ) (v : RealPlane) :
    scaledBracketBumpReal (7 / 6 : ℝ) (p 0 j) ((W u v).1) *
        scaledBracketBumpReal (7 / 6 : ℝ) (p 1 j) ((W u v).2) ≤
      (2 : ℝ) ^ (3 : ℕ) * C_gaussianDomination ^ (2 : ℕ) *
        ∑' m : Fin 2 → ℕ, gaussianExpansionWeight m *
          twoDimensionalGaussian (fun r => gaussianExpansionPair p m r j) u v := by sorry
