-- Prove2me | Theorems.hex_8c.hex_d4.Thm_Auto_aux_caseThree_scratch_caseThree_sum_range36_reindex
-- name    : Auto.aux_caseThree.scratch_caseThree_sum_range36_reindex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:44:04.95156+00:00
-- url     : https://prove2.me/theorems/8cd40966-833e-512b-bca5-500137e370ba
-- title:
--   aux case Three: scratch case Three sum range36 reindex
-- statement:
--   The aux case Three construction uses the scratch case Three sum range36 reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12855-L12896
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12855-L12896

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
open Filter Topology Metric
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness

theorem Auto.aux_caseThree.scratch_caseThree_sum_range36_reindex {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (lamMinus lamPlus : ℤ → ℝ) {R : Type*} [AddCommMonoid R]
    (F : SequencePair × Fin 2 → R) :
    ∑ b ∈ scratch_caseThreeB, F (scratch_caseThreeSlotNat γ i lamMinus lamPlus b) =
      ∑ k : Fin 6, ∑ e : Fin 2, ∑ r : Fin 3,
        F (scratch_caseThreeExactSlotOf (scratch_caseThreeLambda lamMinus lamPlus e)
          (caseTwoOccurrence (aux_hKernelGaussianMultiset γ i)
            (Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm k)) r) := by sorry
