-- Prove2me | Theorems.hex_52.hex_e1.Thm_Auto_aux_inductPositiveTerms_augmentedDeltaRpowLe
-- name    : Auto.aux_inductPositiveTerms.augmentedDeltaRpowLe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:41:34.980298+00:00
-- url     : https://prove2.me/theorems/52e10584-cddd-5d01-910b-0675e1f45441
-- title:
--   aux induct Positive Terms: augmented Delta Rpow Le
-- statement:
--   The aux induct Positive Terms construction uses the augmented Delta Rpow Le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1653-L1708
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1653-L1708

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

theorem Auto.aux_inductPositiveTerms.augmentedDeltaRpowLe {n : ℕ}
    (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C)
    (b : ℕ) (hb : b ∈ w.B) (m : Fin 2 → ℕ) :
    Real.rpow
        (geometricDelta (aux_augmentedIncreaseParameters γ i ι w b hb m) : ℝ)
        (2 - (2 : ℝ) ^ ((γ.k : ℤ) - (n : ℤ) + 2)) ≤
      (1 + C_gaussianDominationCombinedDistance : ℝ) ^ (2 : ℕ) *
          Real.rpow (geometricDelta γ : ℝ)
            (2 - (2 : ℝ) ^ ((γ.k : ℤ) - (n : ℤ) + 2)) *
          (1 + (ι.1.1.natAbs : ℝ)) ^ (2 : ℕ) *
          (1 + (aux_natPairWeight m : ℝ)) ^ (2 : ℕ) := by sorry
