-- Prove2me | Theorems.hex_c9.hex_80.Thm_Auto_aux_inductPositiveTerms_increaseBase_memW0
-- name    : Auto.aux_inductPositiveTerms.increaseBase_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:40:56.69964+00:00
-- url     : https://prove2.me/theorems/c9802f6e-ee8f-4d6d-be38-13f98b52479b
-- title:
--   aux induct Positive Terms: increase Base mem W0
-- statement:
--   The aux induct Positive Terms construction uses the increase Base mem W0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1133-L1173
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1133-L1173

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

theorem Auto.aux_inductPositiveTerms.increaseBase_memW0 {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (i : Fin γ.k) (ι : MultiplierIndex γ) (j : ℤ) :
    MemW0 (increaseBase γ hkn i ι j) := by sorry
