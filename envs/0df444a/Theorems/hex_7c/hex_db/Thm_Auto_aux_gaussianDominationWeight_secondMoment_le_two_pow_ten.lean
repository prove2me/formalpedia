-- Prove2me | Theorems.hex_7c.hex_db.Thm_Auto_aux_gaussianDominationWeight_secondMoment_le_two_pow_ten
-- name    : Auto.aux_gaussianDominationWeight_secondMoment_le_two_pow_ten
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:02:16.703478+00:00
-- url     : https://prove2.me/theorems/7cdb0d62-4a48-507b-a322-83f42ccdeb46
-- title:
--   Auto: aux gaussian Domination Weight second Moment le two pow ten
-- statement:
--   The dyadic two-parameter Gaussian weight has the second moment used in the
--   main induction.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5806-L5919
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5806-L5919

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

theorem Auto.aux_gaussianDominationWeight_secondMoment_le_two_pow_ten :
    (∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m *
      (1 + (aux_natPairWeight m : ℝ)) ^ (2 : ℕ)) ≤ (2 : ℝ) ^ (10 : ℕ) := by sorry
