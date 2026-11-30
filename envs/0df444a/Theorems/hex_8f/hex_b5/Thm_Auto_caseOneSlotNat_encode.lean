-- Prove2me | Theorems.hex_8f.hex_b5.Thm_Auto_caseOneSlotNat_encode
-- name    : Auto.caseOneSlotNat_encode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:56:48.829163+00:00
-- url     : https://prove2.me/theorems/8fb50c01-0f01-5ec6-bffd-d0a46d0ef257
-- title:
--   Auto: case One Slot Nat encode
-- statement:
--   The Auto construction uses the case One Slot Nat encode property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5460-L5467
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5460-L5467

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

theorem Auto.caseOneSlotNat_encode {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (k : Fin 6) (r : Fin 5) :
    caseOneSlotNat γ ι i (k.1 * 5 + r.1) =
      caseOneExactSlotOf (caseOneLambda γ ι i)
        (caseOneOccurrence (aux_hKernelGaussianMultiset γ i)
          (Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm k)) r := by sorry
