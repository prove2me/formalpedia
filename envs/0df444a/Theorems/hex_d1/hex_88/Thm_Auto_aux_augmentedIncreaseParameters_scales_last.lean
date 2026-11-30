-- Prove2me | Theorems.hex_d1.hex_88.Thm_Auto_aux_augmentedIncreaseParameters_scales_last
-- name    : Auto.aux_augmentedIncreaseParameters_scales_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:40:09.030272+00:00
-- url     : https://prove2.me/theorems/d1880bdb-0f95-55ae-8778-5366d703cde5
-- title:
--   Auto: aux augmented Increase Parameters scales last
-- statement:
--   The Auto construction uses the aux augmented Increase Parameters scales last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L524-L530
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L524-L530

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

theorem Auto.aux_augmentedIncreaseParameters_scales_last {n : ℕ} (γ : GeometricParameters n)
    {hkn : γ.k ≤ n - 1} (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C) (b : ℕ) (hb : b ∈ w.B)
    (m : Fin 2 → ℕ) :
    (aux_augmentedIncreaseParameters γ i ι w b hb m).scales (Fin.last γ.k) =
      aux_sigmaScalePair γ ι i := by sorry
