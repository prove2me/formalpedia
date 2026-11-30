-- Prove2me | Theorems.hex_54.hex_4e.Thm_Auto_aux_inductPositiveTerms_gaussianPartialTerm_memW0
-- name    : Auto.aux_inductPositiveTerms.gaussianPartialTerm_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:22:10.640144+00:00
-- url     : https://prove2.me/theorems/544e2615-40d7-5417-a1db-3259e1bc75bf
-- title:
--   aux induct Positive Terms: gaussian Partial Term mem W0
-- statement:
--   The aux induct Positive Terms construction uses the gaussian Partial Term mem W0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1321-L1342
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1321-L1342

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

theorem Auto.aux_inductPositiveTerms.gaussianPartialTerm_memW0 {n : ℕ}
    (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C)
    (c : ℝ) (hc : 0 ≤ c) (N : ℕ) (j : ℤ) :
    MemW0 (gaussianPartialTerm γ i ι w c N j) := by sorry
