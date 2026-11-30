-- Prove2me | Theorems.hex_5d.hex_29.Thm_Auto_aux_sigmaMultiplier_eq_sigmaScale
-- name    : Auto.aux_sigmaMultiplier_eq_sigmaScale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:20:53.480429+00:00
-- url     : https://prove2.me/theorems/5d29f0be-6748-48d6-8c13-c192ca9f4cf7
-- title:
--   Auto: aux sigma Multiplier eq sigma Scale
-- statement:
--   The Auto construction uses the aux sigma Multiplier eq sigma Scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L145-L151
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L145-L151

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section

theorem Auto.aux_sigmaMultiplier_eq_sigmaScale {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ) :
    sigmaMultiplier γ ι i j =
      squareRootGaussianDifference (aux_sigmaScale γ ι i) (aux_sigmaScale_spaced γ ι i) j := by sorry
