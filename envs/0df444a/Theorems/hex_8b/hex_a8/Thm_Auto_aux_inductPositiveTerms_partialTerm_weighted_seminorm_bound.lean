-- Prove2me | Theorems.hex_8b.hex_a8.Thm_Auto_aux_inductPositiveTerms_partialTerm_weighted_seminorm_bound
-- name    : Auto.aux_inductPositiveTerms.partialTerm_weighted_seminorm_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:42:03.752081+00:00
-- url     : https://prove2.me/theorems/8ba8130d-8bef-4d1a-a079-8d20ba968f34
-- title:
--   aux induct Positive Terms: partial Term weighted seminorm bound
-- statement:
--   The aux induct Positive Terms construction uses the partial Term weighted seminorm bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1802-L1931
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1802-L1931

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

theorem Auto.aux_inductPositiveTerms.partialTerm_weighted_seminorm_bound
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
      ENNReal.ofReal
        (C_inductPositiveTermsImplyIncreaseData * C *
          Real.rpow 2 (-((ι.1.1.natAbs : ℝ) / 2)) *
          (1 + (ι.1.1.natAbs : ℝ)) ^ (2 : ℕ) *
          Real.rpow (geometricDelta γ : ℝ)
            (2 - (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 2)) *
          (aux_gaussianDominationWeight (finTwoNatEnum N) *
            (1 + (aux_natPairWeight (finTwoNatEnum N) : ℝ)) ^ (2 : ℕ)) / (2 : ℝ) ^ (10 : ℕ)) := by sorry
