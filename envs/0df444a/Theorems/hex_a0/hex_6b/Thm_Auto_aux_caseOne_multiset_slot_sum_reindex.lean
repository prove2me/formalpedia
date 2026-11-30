-- Prove2me | Theorems.hex_a0.hex_6b.Thm_Auto_aux_caseOne_multiset_slot_sum_reindex
-- name    : Auto.aux_caseOne_multiset_slot_sum_reindex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:28:05.736106+00:00
-- url     : https://prove2.me/theorems/a06b6bc7-e70c-5b78-8b42-5561f51bba4b
-- title:
--   Auto: aux case One multiset slot sum reindex
-- statement:
--   The Auto construction uses the aux case One multiset slot sum reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7442-L7473
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7442-L7473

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

theorem Auto.aux_caseOne_multiset_slot_sum_reindex {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ) (v : RealPlane) :
    ((aux_hKernelGaussianMultiset γ i).map
      (fun q => ∑ r : Fin 5,
        aux_caseOneExactSlotTerm (caseOneLambda γ ι i) q j v r)).sum =
      ∑ b ∈ caseOneB,
        aux_caseOneSlotProduct j v (caseOneSlotNat γ ι i b) := by sorry
