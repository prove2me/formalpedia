-- Prove2me | Theorems.hex_bc.hex_bd.Thm_Auto_aux_reductionGaussianExpansion_finite_summable
-- name    : Auto.aux_reductionGaussianExpansion_finite_summable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:32:16.94249+00:00
-- url     : https://prove2.me/theorems/bcbdf374-c77f-5274-85de-674919b8b53f
-- title:
--   Auto: aux reduction Gaussian Expansion finite summable
-- statement:
--   Pointwise convergence for a finite, label-preserving family of Gaussian
--   expansions.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5445-L5470
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5445-L5470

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

theorem Auto.aux_reductionGaussianExpansion_finite_summable
    {α : Type*} (B : Finset α) (p : α → SequencePair)
    (hp : ∀ b ∈ B, ∀ r : Fin 2, SpacedSequence (p b r))
    (u : α → Fin 2) (j : ℤ) (v : RealPlane) :
    Summable (fun m : Fin 2 → ℕ => gaussianExpansionWeight m *
      ∑ b ∈ B, twoDimensionalGaussian
        (fun r => gaussianExpansionPair (p b) m r j) (u b) v) := by sorry
