-- Prove2me | Theorems.hex_8b.hex_ad.Thm_Auto_aux_gaussianDominationWeight_secondMoment_summable
-- name    : Auto.aux_gaussianDominationWeight_secondMoment_summable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:03:05.005138+00:00
-- url     : https://prove2.me/theorems/8bad4d3b-81eb-4b25-a9ef-3087eec37905
-- title:
--   Auto: aux gaussian Domination Weight second Moment summable
-- statement:
--   The weighted second moment of the dyadic Gaussian-domination series is summable.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5721-L5800
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5721-L5800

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

theorem Auto.aux_gaussianDominationWeight_secondMoment_summable :
    Summable (fun m : Fin 2 → ℕ => aux_gaussianDominationWeight m *
      (1 + (aux_natPairWeight m : ℝ)) ^ (2 : ℕ)) := by sorry
