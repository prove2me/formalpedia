-- Prove2me | Theorems.hex_d1.hex_54.Thm_Auto_aux_inductPositiveTerms_gaussianPartialTerm_nonneg
-- name    : Auto.aux_inductPositiveTerms.gaussianPartialTerm_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:23:34.742519+00:00
-- url     : https://prove2.me/theorems/d154f91f-bebe-402d-a9b7-c04334f1bfa9
-- title:
--   aux induct Positive Terms: gaussian Partial Term nonneg
-- statement:
--   The aux induct Positive Terms construction uses the gaussian Partial Term nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1344-L1358
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1344-L1358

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

theorem Auto.aux_inductPositiveTerms.gaussianPartialTerm_nonneg {n : ℕ}
    (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C)
    (c : ℝ) (hc : 0 ≤ c) (N : ℕ) (j : ℤ)
    (x : RealVector γ.k × RealVector γ.k) :
    0 ≤ gaussianPartialTerm γ i ι w c N j x := by sorry
