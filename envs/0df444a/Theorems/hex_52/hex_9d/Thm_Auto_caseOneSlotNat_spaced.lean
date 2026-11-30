-- Prove2me | Theorems.hex_52.hex_9d.Thm_Auto_caseOneSlotNat_spaced
-- name    : Auto.caseOneSlotNat_spaced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:23:16.590998+00:00
-- url     : https://prove2.me/theorems/529d11a3-d6d6-5792-9ab7-cad2d795e983
-- title:
--   Auto: case One Slot Nat spaced
-- statement:
--   The Auto construction uses the case One Slot Nat spaced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5349-L5366
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5349-L5366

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

theorem Auto.caseOneSlotNat_spaced {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (b : ℕ) :
    ∀ r : Fin 2, SpacedSequence ((caseOneSlotNat γ ι i b).1 r) := by sorry
