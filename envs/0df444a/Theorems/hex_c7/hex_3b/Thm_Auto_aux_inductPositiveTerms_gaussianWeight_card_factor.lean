-- Prove2me | Theorems.hex_c7.hex_3b.Thm_Auto_aux_inductPositiveTerms_gaussianWeight_card_factor
-- name    : Auto.aux_inductPositiveTerms.gaussianWeight_card_factor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:41:42.520379+00:00
-- url     : https://prove2.me/theorems/c73b6cab-d362-5109-a3f1-5720462040a7
-- title:
--   aux induct Positive Terms: gaussian Weight card factor
-- statement:
--   The aux induct Positive Terms construction uses the gaussian Weight card factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1777-L1800
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1777-L1800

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

theorem Auto.aux_inductPositiveTerms.gaussianWeight_card_factor
    {n : ℕ} (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C)
    (m : Fin 2 → ℕ) :
    (∑ _b : {b // b ∈ w.B},
      aux_gaussianDominationWeight m *
        (1 + (aux_natPairWeight m : ℝ)) ^ (2 : ℕ)) ≤
      C_gaussianDominationCombinedCard *
        (aux_gaussianDominationWeight m *
          (1 + (aux_natPairWeight m : ℝ)) ^ (2 : ℕ)) := by sorry
