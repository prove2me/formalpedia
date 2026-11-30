-- Prove2me | Theorems.hex_db.hex_41.Thm_Auto_aux_sMultiplier_augmentedIncreaseParameters_last
-- name    : Auto.aux_sMultiplier_augmentedIncreaseParameters_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:29:17.048286+00:00
-- url     : https://prove2.me/theorems/db41b043-af95-55ea-aa25-e433662c286f
-- title:
--   Auto: aux s Multiplier augmented Increase Parameters last
-- statement:
--   The final-coordinate multiplier of the augmented parameters is the sigma multiplier.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L533-L545
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L533-L545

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

theorem Auto.aux_sMultiplier_augmentedIncreaseParameters_last {n : ℕ} (γ : GeometricParameters n)
    {hkn : γ.k ≤ n - 1} (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C) (b : ℕ) (hb : b ∈ w.B)
    (m : Fin 2 → ℕ) (j : ℤ) :
    sMultiplier (aux_augmentedIncreaseParameters γ i ι w b hb m) (Fin.last γ.k) j =
      sigmaMultiplier γ ι i j := by sorry
