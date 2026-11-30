-- Prove2me | Theorems.hex_c6.hex_3a.Thm_Auto_aux_multiplierIndex_cases
-- name    : Auto.aux_multiplierIndex_cases
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:52:47.431886+00:00
-- url     : https://prove2.me/theorems/c63afcd2-052f-5efb-a858-fff4c43fe844
-- title:
--   Auto: aux multiplier Index cases
-- statement:
--   The multiplier-index definition has exactly the three analytic cases used in the
--   Gaussian-domination argument.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L2769-L2779
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L2769-L2779

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section

theorem Auto.aux_multiplierIndex_cases {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) :
    (0 < ι.1.1 ∧ ι.1.2 = 0) ∨ (ι.1.1 < 0 ∧ ι.1.2 = 0) ∨
      (ι.1.1 = 0 ∧ ι.1.2.natAbs ≤ geometricDelta γ) := by sorry
