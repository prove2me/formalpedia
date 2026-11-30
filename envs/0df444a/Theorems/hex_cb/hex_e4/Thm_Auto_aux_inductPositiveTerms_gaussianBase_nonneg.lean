-- Prove2me | Theorems.hex_cb.hex_e4.Thm_Auto_aux_inductPositiveTerms_gaussianBase_nonneg
-- name    : Auto.aux_inductPositiveTerms.gaussianBase_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:40:47.186778+00:00
-- url     : https://prove2.me/theorems/cbe4efe3-995b-5c65-9ae7-74dea5d1a754
-- title:
--   aux induct Positive Terms: gaussian Base nonneg
-- statement:
--   The aux induct Positive Terms construction uses the gaussian Base nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1235-L1252
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1235-L1252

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

theorem Auto.aux_inductPositiveTerms.gaussianBase_nonneg {n : ℕ}
    (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C)
    (b : ℕ) (hb : b ∈ w.B) (m : Fin 2 → ℕ) (j : ℤ)
    (x : RealVector γ.k × RealVector γ.k) :
    0 ≤ gaussianBase γ i ι w b m j x := by sorry
