-- Prove2me | Theorems.hex_cc.hex_0f.Thm_Auto_aux_inductPositiveTerms_partialTerm_seminorm_le_branch_sum
-- name    : Auto.aux_inductPositiveTerms.partialTerm_seminorm_le_branch_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:41:59.490455+00:00
-- url     : https://prove2.me/theorems/cc0fb0d8-1975-4ffc-beb9-045afcdf4c46
-- title:
--   aux induct Positive Terms: partial Term seminorm le branch sum
-- statement:
--   The aux induct Positive Terms construction uses the partial Term seminorm le branch sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1710-L1775
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1710-L1775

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
open Auto.aux_inductPositiveTerms

theorem Auto.aux_inductPositiveTerms.partialTerm_seminorm_le_branch_sum
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) {C : ℝ}
    (hC : 1 ≤ C)
    (hIPT : InductPositiveTerms n (k + 1) C (by omega) (by omega) hC)
    (γ : GeometricParameters n) (hγ : γ.k = k)
    (i : Fin γ.k) (ι : MultiplierIndex γ)
    (w : aux_GaussianDominationWitness γ (by simpa [hγ] using hkn) i ι
      C_gaussianDominationCombined)
    (N : ℕ) :
    kernelSequenceSeminorm n (γ.k + 1) (by omega) (by omega)
      (fun j => tensorSquareExtension (γ.k + 1) (by omega) (Fin.last γ.k)
        (gaussianPartialTerm γ i ι w C_gaussianDominationCombined N j)
        (sigmaMultiplier γ ι i j)) ≤
      ∑ b : {b // b ∈ w.B},
        ENNReal.ofReal
          (C_gaussianDominationCombined *
            Real.rpow 2 (-((ι.1.1.natAbs : ℝ) / 2)) *
            aux_gaussianDominationWeight (finTwoNatEnum N)) *
        ENNReal.ofReal
          (C * Real.rpow
            (geometricDelta (aux_augmentedIncreaseParameters γ i ι w b.1 b.2
              (finTwoNatEnum N)) : ℝ)
            (2 - (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 2))) := by sorry
