-- Prove2me | Theorems.hex_62.hex_f2.Thm_Auto_caseOneLambda_spaced
-- name    : Auto.caseOneLambda_spaced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:13:15.358251+00:00
-- url     : https://prove2.me/theorems/62f27cf5-f5dc-5b46-b3eb-07133811d827
-- title:
--   Auto: case One Lambda spaced
-- statement:
--   The Auto construction uses the case One Lambda spaced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5043-L5047
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5043-L5047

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

theorem Auto.caseOneLambda_spaced {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ)
    (i : Fin γ.k) : SpacedSequence (caseOneLambda γ ι i) := by sorry
