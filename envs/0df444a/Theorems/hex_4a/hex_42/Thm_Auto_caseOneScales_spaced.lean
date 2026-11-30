-- Prove2me | Theorems.hex_4a.hex_42.Thm_Auto_caseOneScales_spaced
-- name    : Auto.caseOneScales_spaced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:55:39.625644+00:00
-- url     : https://prove2.me/theorems/4a42223d-6d29-4baf-9640-067891b5024b
-- title:
--   Auto: case One Scales spaced
-- statement:
--   The Auto construction uses the case One Scales spaced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5368-L5372
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5368-L5372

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

theorem Auto.caseOneScales_spaced {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (b : ℕ) (m : Fin 2 → ℕ) (r : Fin 2) :
    SpacedSequence (caseOneScales γ ι i b m r) := by sorry
