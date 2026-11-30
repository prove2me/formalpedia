-- Prove2me | Theorems.hex_9e.hex_42.Thm_Auto_aux_inductPositiveTerms_increaseBase_eq_outer_mul_abs
-- name    : Auto.aux_inductPositiveTerms.increaseBase_eq_outer_mul_abs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:40:51.661131+00:00
-- url     : https://prove2.me/theorems/9e424aa6-1816-57ca-9971-0679a5d4a453
-- title:
--   aux induct Positive Terms: increase Base eq outer mul abs
-- statement:
--   The aux induct Positive Terms construction uses the increase Base eq outer mul abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1254-L1262
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1254-L1262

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

theorem Auto.aux_inductPositiveTerms.increaseBase_eq_outer_mul_abs {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (i : Fin γ.k) (ι : MultiplierIndex γ) (j : ℤ)
    (x : RealVector γ.k × RealVector γ.k) :
    increaseBase γ hkn i ι j x =
      outerGaussianProduct γ i j x *
        |nMultiplier γ hkn ι i j (x.1 i, x.2 i)| := by sorry
